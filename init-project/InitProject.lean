import Lean
import InitProject.GamblersRuin

set_option warningAsError true

namespace ProbBMC

/-- Unnormalized accepted return and acceptance probability, respectively. -/
structure Moments where
  numerator : Rat
  mass : Rat
  deriving DecidableEq

def Moments.scale (w : Rat) (m : Moments) : Moments :=
  ⟨w * m.numerator, w * m.mass⟩

def Moments.add (a b : Moments) : Moments :=
  ⟨a.numerator + b.numerator, a.mass + b.mass⟩

def Moments.mean (m : Moments) : Rat := m.numerator / m.mass

def observe (ok : Bool) (x : Rat) : Moments :=
  if ok then ⟨x, 1⟩ else ⟨0, 0⟩

def bern (p : Rat) (heads tails : Moments) : Moments :=
  (heads.scale p).add (tails.scale (1 - p))

/-- The inclusive uniform draw on 1 through n. -/
def uniform (n : Nat) (next : Nat → Moments) : Moments :=
  ((List.range n).foldl (fun (acc : Moments) i => acc.add (next (i + 1))) ⟨0, 0⟩).scale
    (1 / (n : Rat))

/-- A terminating path with its original probability and observation outcome. -/
structure Path where
  weight : Rat
  value : Rat
  accepted : Bool

def Path.reweight (w : Rat) (path : Path) : Path :=
  { path with weight := w * path.weight }

def pathMoments : List Path → Moments
  | [] => ⟨0, 0⟩
  | path :: rest => (⟨path.weight * path.value, path.weight⟩ : Moments).add (pathMoments rest)

def acceptedPaths (paths : List Path) : List Path :=
  paths.filter Path.accepted

/-- Reject failed observations and renormalize the surviving path weights.
    If the acceptance mass is zero there is no conditional distribution. -/
def condition (paths : List Path) : Option (List Path) :=
  let accepted := acceptedPaths paths
  let mass := (pathMoments accepted).mass
  if mass = 0 then none else some (accepted.map (Path.reweight mass⁻¹))

theorem pathMoments_reweight (w : Rat) (paths : List Path) :
    pathMoments (paths.map (Path.reweight w)) = (pathMoments paths).scale w := by
  induction paths with
  | nil => simp [pathMoments, Moments.scale]
  | cons path rest ih =>
    simp [pathMoments, Path.reweight, ih, Moments.add, Moments.scale, Moments.mk.injEq]
    grind

theorem condition_zero (paths : List Path) (hz : (pathMoments (acceptedPaths paths)).mass = 0) :
    condition paths = none := by simp [condition, hz]

theorem condition_positive (paths : List Path)
    (hp : 0 < (pathMoments (acceptedPaths paths)).mass) :
    ∃ normalized, condition paths = some normalized ∧
      pathMoments normalized = ⟨(pathMoments (acceptedPaths paths)).mean, 1⟩ := by
  let accepted := acceptedPaths paths
  let mass := (pathMoments accepted).mass
  have hn : mass ≠ 0 := by
    change 0 < mass at hp
    grind
  refine ⟨accepted.map (Path.reweight mass⁻¹), ?_, ?_⟩
  · simp [condition, show (pathMoments (acceptedPaths paths)).mass ≠ 0 from hn, accepted, mass]
  · rw [pathMoments_reweight]
    change Moments.mk (mass⁻¹ * (pathMoments accepted).numerator) (mass⁻¹ * mass) =
      ⟨(pathMoments accepted).mean, 1⟩
    rw [Rat.inv_mul_cancel mass hn]
    simp [Moments.mean, Rat.div_def, mass, Rat.mul_comm]

/-- Every surviving branch satisfies the observation and retains its return value.
    The only change to that branch is division by the total accepted mass. -/
theorem conditioned_path_origin (paths normalized : List Path)
    (hc : condition paths = some normalized) (updated : Path) (hmem : updated ∈ normalized) :
    ∃ original ∈ paths, original.accepted = true ∧ updated.accepted = true ∧
      updated.value = original.value ∧
      updated.weight = original.weight / (pathMoments (acceptedPaths paths)).mass := by
  by_cases hz : (pathMoments (acceptedPaths paths)).mass = 0
  · rw [condition_zero paths hz] at hc
    contradiction
  · simp only [condition, hz, ite_false] at hc
    have he := Option.some.inj hc
    rw [← he] at hmem
    obtain ⟨original, ho, hr⟩ := List.mem_map.mp hmem
    change original ∈ paths.filter Path.accepted at ho
    obtain ⟨hin, hok⟩ := List.mem_filter.mp ho
    refine ⟨original, hin, hok, ?_, ?_, ?_⟩
    · rw [← hr]; exact hok
    · rw [← hr]; rfl
    · rw [← hr]
      simp [Path.reweight, Rat.div_def, Rat.mul_comm]

def observePath (ok : Bool) (x : Rat) : List Path := [⟨1, x, ok⟩]

def bernPaths (p : Rat) (heads tails : List Path) : List Path :=
  heads.map (Path.reweight p) ++ tails.map (Path.reweight (1-p))

theorem observe_filters (ok : Bool) (x : Rat) :
    pathMoments (acceptedPaths (observePath ok x)) = observe ok x := by
  cases ok <;> simp [observePath, acceptedPaths, pathMoments, Moments.add, observe] <;> grind

theorem pathMoments_append (xs ys : List Path) :
    pathMoments (xs ++ ys) = (pathMoments xs).add (pathMoments ys) := by
  induction xs with
  | nil => cases h : pathMoments ys; simp [pathMoments, Moments.add, h] <;> grind
  | cons x xs ih =>
    simp [pathMoments, ih, Moments.add, Moments.mk.injEq]
    grind

theorem acceptedPaths_reweight (w : Rat) (paths : List Path) :
    acceptedPaths (paths.map (Path.reweight w)) = (acceptedPaths paths).map (Path.reweight w) := by
  induction paths with
  | nil => rfl
  | cons path rest ih =>
    unfold acceptedPaths at ih ⊢
    cases h : path.accepted <;> simp [Path.reweight, h, ih]

theorem bern_conditions (p : Rat) (heads tails : List Path) :
    pathMoments (acceptedPaths (bernPaths p heads tails)) =
      bern p (pathMoments (acceptedPaths heads)) (pathMoments (acceptedPaths tails)) := by
  simp only [bernPaths, acceptedPaths, List.filter_append]
  change pathMoments (acceptedPaths (heads.map (Path.reweight p)) ++
    acceptedPaths (tails.map (Path.reweight (1-p)))) = _
  rw [pathMoments_append, acceptedPaths_reweight, acceptedPaths_reweight,
    pathMoments_reweight, pathMoments_reweight]
  rfl

/-- Enumerate each uniform branch with its original share of probability mass. -/
def uniformPaths (n : Nat) (next : Nat → List Path) : List Path :=
  ((List.range n).foldl (fun acc i => acc ++ next (i+1)) []).map (Path.reweight (1/(n : Rat)))

theorem uniform_conditions (n : Nat) (next : Nat → List Path) :
    pathMoments (acceptedPaths (uniformPaths n next)) =
      uniform n (fun i => pathMoments (acceptedPaths (next i))) := by
  have fold (indices : List Nat) (acc : List Path) :
      pathMoments (acceptedPaths (indices.foldl (fun xs i => xs ++ next (i+1)) acc)) =
        indices.foldl (fun m i => m.add (pathMoments (acceptedPaths (next (i+1)))))
          (pathMoments (acceptedPaths acc)) := by
    induction indices generalizing acc with
    | nil => rfl
    | cons i rest ih =>
      rw [List.foldl_cons, List.foldl_cons, ih]
      simp only [acceptedPaths, List.filter_append, pathMoments_append]
  simp only [uniformPaths, acceptedPaths_reweight, pathMoments_reweight, fold]
  rfl

/-- EvenGeo0 counts every toss. The Boolean tracks whether the count is even. -/
def evenGeo0 (p t : Rat) (even : Bool) : Moments :=
  if even then ⟨t*(1-p)/(2-p) + 2*(1-p)/(p*(2-p)^2), (1-p)/(2-p)⟩
  else ⟨t/(2-p) + (1+(1-p)^2)/(p*(2-p)^2), 1/(2-p)⟩

/-- EvenGeo1 counts failures. Step2Even scales that return by two. -/
def evenFailures (p t scale : Rat) (even : Bool) : Moments :=
  (if even then Moments.mk (t/(2-p) + 2*(1-p)^2/(p*(2-p)^2)) (1/(2-p))
   else ⟨t*(1-p)/(2-p) + (1-p)*(1+(1-p)^2)/(p*(2-p)^2), (1-p)/(2-p)⟩)
    |> fun m : Moments => ⟨scale * m.numerator, m.mass⟩

theorem evenGeo0_step (p t : Rat) (even : Bool) (hp : 0 < p) (hp' : p < 1) :
    evenGeo0 p t even =
      bern p (observe (!even) (t+1)) (evenGeo0 p (t+1) (!even)) := by
  have hp0 : p ≠ 0 := by grind
  have hd : 2-p ≠ 0 := by grind
  cases even <;> simp [evenGeo0, bern, observe, Moments.scale, Moments.add, Moments.mk.injEq] <;> grind

/-- The parity Boolean used by the loop model agrees with the integer counter. -/
theorem parity_after_increment (t : Nat) :
    decide ((t+1) % 2 = 0) = !(decide (t % 2 = 0)) := by
  by_cases h : t % 2 = 0
  · have h' : (t+1) % 2 ≠ 0 := by omega
    simp [h, h']
  · have h' : (t+1) % 2 = 0 := by omega
    simp [h, h']

/-- The state-dependent formulas as printed in the manuscript. -/
def evenGeo0Printed (p : Rat) (active : Bool) (t : Nat) : Moments :=
  let even := t % 2 = 0
  ⟨(if active then 2*(1-p)/(p*(2-p)^2) else 0) + (if even then (t : Rat) else 0),
   (if active then -1/(2-p) else 0) + (if even then 1 else 0)⟩

/-- Compute the original candidate at entry and through its actual successors. -/
theorem evenGeo0_printed_candidates_fail :
    let entry := evenGeo0Printed (1/2) true 0
    let step := bern (1/2) (evenGeo0Printed (1/2) false 1) (evenGeo0Printed (1/2) true 1)
    entry = ⟨8/9, 1/3⟩ ∧ step = ⟨4/9, -1/3⟩ ∧ entry ≠ step := by
  cbv
  decide

theorem evenFailures_step (p t s : Rat) (even : Bool) (hp : 0 < p) (hp' : p ≤ 1) :
    evenFailures p t s even =
      bern p (observe even (s*t)) (evenFailures p (t+1) s (!even)) := by
  have hp0 : p ≠ 0 := by grind
  have hd : 2-p ≠ 0 := by grind
  cases even <;> simp [evenFailures, bern, observe, Moments.scale, Moments.add, Moments.mk.injEq] <;> grind

/-- Follow the success branch or continue along the failure branch. The cutoff
    specifies what contributes after all n available iterations have been used. -/
def unroll {State : Type} (p : Rat) (head : State → Moments) (tail : State → State)
    (cutoff : State → Moments) : Nat → State → Moments
  | 0, state => cutoff state
  | n+1, state => bern p (head state) (unroll p head tail cutoff n (tail state))

/-- A one-step invariant reconstructs the bounded execution exactly when used
    as the cutoff continuation. -/
theorem unroll_with_invariant {State : Type} (p : Rat) (head : State → Moments)
    (tail : State → State) (inv : State → Moments)
    (step : ∀ state, inv state = bern p (head state) (inv (tail state)))
    (n : Nat) (state : State) :
    unroll p head tail inv n state = inv state := by
  induction n generalizing state with
  | zero => rfl
  | succ n ih =>
    rw [unroll, ih, ← step]

def tailState {State : Type} (tail : State → State) : Nat → State → State
  | 0, state => state
  | n+1, state => tailState tail n (tail state)

/-- Difference between the cutoff execution and the zero-cutoff execution:
    only the all-tails path can reach the cutoff. -/
theorem unroll_cutoff {State : Type} (p : Rat) (head : State → Moments) (tail : State → State)
    (cutoff : State → Moments) (n : Nat) (state : State) :
    unroll p head tail cutoff n state =
      (unroll p head tail (fun _ => ⟨0, 0⟩) n state).add
        ((cutoff (tailState tail n state)).scale ((1-p)^n)) := by
  induction n generalizing state with
  | zero =>
    cases h : cutoff state
    simp [unroll, tailState, h, Moments.add, Moments.scale] <;> grind
  | succ n ih =>
    rw [unroll, ih, unroll]
    simp [tailState, bern, Moments.add, Moments.scale, Moments.mk.injEq,
      Rat.pow_succ]
    grind

/-- Execution from a natural-number toss count, with the observation evaluated
    at the successor where the head exits the loop. -/
def evenGeo0Exit (t : Nat) : Moments :=
  observe (decide ((t+1) % 2 = 0)) ((t+1 : Nat) : Rat)

def evenGeo0AtCount (p : Rat) (t : Nat) : Moments :=
  evenGeo0 p (t : Rat) (decide (t % 2 = 0))

theorem evenGeo0_count_step (p : Rat) (hp : 0 < p) (hp' : p < 1) (t : Nat) :
    evenGeo0AtCount p t = bern p (evenGeo0Exit t) (evenGeo0AtCount p (t+1)) := by
  simpa [evenGeo0AtCount, evenGeo0Exit, parity_after_increment] using
    evenGeo0_step p (t : Rat) (decide (t % 2 = 0)) hp hp'

theorem evenGeo0_unroll (p : Rat) (hp : 0 < p) (hp' : p < 1) (n t : Nat) :
    unroll p evenGeo0Exit Nat.succ (evenGeo0AtCount p) n t = evenGeo0AtCount p t :=
  unroll_with_invariant p evenGeo0Exit Nat.succ (evenGeo0AtCount p)
    (evenGeo0_count_step p hp hp') n t

theorem evenGeo0_bounded_with_remainder (p : Rat) (hp : 0 < p) (hp' : p < 1)
    (n t : Nat) :
    evenGeo0AtCount p t =
      (unroll p evenGeo0Exit Nat.succ (fun _ => ⟨0, 0⟩) n t).add
        ((evenGeo0AtCount p (tailState Nat.succ n t)).scale ((1-p)^n)) := by
  rw [← unroll_cutoff, evenGeo0_unroll p hp hp']

/-- A benchmark agrees with the reported entry moments and conditional mean. -/
abbrev Reports (m : Moments) (a b ratio : Rat) : Prop :=
  m = ⟨a, b⟩ ∧ 0 < m.mass ∧ m.mean = ratio

theorem evenGeo0_entry (p : Rat) (hp : 0 < p) (hp' : p < 1) :
    Reports (evenGeo0 p 0 true) (2*(1-p)/(p*(2-p)^2)) ((1-p)/(2-p))
      (2/(p*(2-p))) := by
  have hd : 0 < 2-p := by grind
  have hb : 0 < (1-p)/(2-p) := by
    rw [Rat.div_def]
    exact Rat.mul_pos (by grind : 0 < 1-p) (Rat.inv_pos.mpr hd)
  simp only [Reports, evenGeo0, ite_true, Moments.mean, Moments.mk.injEq]
  refine ⟨⟨by grind, trivial⟩, hb, ?_⟩
  simp only [Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv, Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
  grind

theorem evenGeo1_entry (p : Rat) (hp : 0 < p) (hp' : p ≤ 1) :
    Reports (evenFailures p 0 1 true) (2*(1-p)^2/(p*(2-p)^2)) (1/(2-p))
      (2*(1-p)^2/(p*(2-p))) := by
  have hd : 0 < 2-p := by grind
  have hb : 0 < (1 : Rat)/(2-p) := by
    rw [Rat.div_def]
    simpa using (Rat.inv_pos.mpr hd)
  simp only [Reports, evenFailures, ite_true, Moments.mean, Moments.mk.injEq]
  refine ⟨⟨by grind, trivial⟩, hb, ?_⟩
  simp only [Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv, Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
  grind

theorem step2Even_entry (p : Rat) (hp : 0 < p) (hp' : p ≤ 1) :
    Reports (evenFailures p 0 2 true) (4*(1-p)^2/(p*(2-p)^2)) (1/(2-p))
      (4*(1-p)^2/(p*(2-p))) := by
  have hd : 0 < 2-p := by grind
  have hb : 0 < (1 : Rat)/(2-p) := by
    rw [Rat.div_def]
    simpa using (Rat.inv_pos.mpr hd)
  simp only [Reports, evenFailures, ite_true, Moments.mean, Moments.mk.injEq]
  refine ⟨⟨by grind, trivial⟩, hb, ?_⟩
  simp only [Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv, Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
  grind

def geo1PlusExit (t : Rat) : Moments :=
  bern (1/2) (observe true (t+2)) (observe false 0)

def geo1Plus (p t : Rat) : Moments := ⟨(t+2)/2 + (1-p)/(2*p), 1/2⟩

theorem geo1Plus_step (p t : Rat) (hp : 0 < p) :
    geo1Plus p t = bern p (geo1PlusExit t) (geo1Plus p (t + 1)) := by
  simp [geo1Plus, geo1PlusExit, bern, observe, Moments.scale, Moments.add, Moments.mk.injEq]
  grind

theorem geo1Plus_entry (p : Rat) (hp : 0 < p) :
    Reports (geo1Plus p 0) ((1+p)/(2*p)) (1/2) ((1+p)/p) := by
  simp [Reports, geo1Plus, Moments.mean]
  grind

/-- A fair-coin waiting loop whose counter is unused preserves the suffix moments. -/
theorem fairWait_step (next : Moments) : bern (1/2) next next = next := by
  cases next
  simp [bern, Moments.scale, Moments.add, Moments.mk.injEq]
  grind

def postBern (p reward : Rat) : Moments :=
  bern (1/2) (bern p (observe true reward) (observe false 0)) (observe true 0)

theorem postBernM_entry (p M : Rat) (hp : 0 ≤ p) :
    Reports (postBern p M) (M*p/2) ((1+p)/2) (M*p/(1+p)) := by
  simp [Reports, postBern, bern, observe, Moments.scale, Moments.add, Moments.mean,
    Moments.mk.injEq]
  grind

theorem scalePosCond_entry (p : Rat) (hp : 0 ≤ p) :
    Reports (postBern p 5) (5*p/2) ((1+p)/2) (5*p/(1+p)) :=
  postBernM_entry p 5 hp

def bayes01 (p : Rat) : Moments :=
  bern (1/2)
    (bern p (bern p (observe true 0) (observe true 1)) (observe false 0))
    (observe true 0)

theorem bayes01_entry (p : Rat) (hp : 0 ≤ p) :
    Reports (bayes01 p) (p*(1-p)/2) ((1+p)/2) (p*(1-p)/(1+p)) := by
  simp [Reports, bayes01, bern, observe, Moments.scale, Moments.add, Moments.mean,
    Moments.mk.injEq]
  grind

def mixRat (a c : Rat) : Moments :=
  bern (1/2)
    (bern (a / max a c) (observe true 1) (observe false 0))
    (bern (c / max a c) (observe true 0) (observe false 0))

theorem mixRat_entry (a c : Rat) (ha : 0 ≤ a) (hc : 0 ≤ c) (hs : 0 < a+c) :
    Reports (mixRat a c) (a/(2*max a c)) ((a+c)/(2*max a c)) (a/(a+c)) := by
  have hm : 0 < max a c := by grind
  have hb : 0 < (a+c)/(2*max a c) := by
    rw [Rat.div_def]
    exact Rat.mul_pos hs (Rat.inv_pos.mpr (Rat.mul_pos (by decide) hm))
  have hpair : mixRat a c = ⟨a/(2*max a c), (a+c)/(2*max a c)⟩ := by
    simp [mixRat, bern, observe, Moments.scale, Moments.add, Moments.mk.injEq]
    grind
  rw [hpair]
  refine ⟨rfl, hb, ?_⟩
  simp only [Moments.mean, Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv]
  grind

def pickMul (p multiplier : Rat) : Moments :=
  bern (1/2) (bern p (observe true multiplier) (observe true 0)) (observe false 0)

theorem pickMul_entry (p : Rat) : Reports (pickMul p 12) (6*p) (1/2) (12*p) := by
  simp [Reports, pickMul, bern, observe, Moments.scale, Moments.add, Moments.mean,
    Moments.mk.injEq]
  grind

def uniPick (p : Rat) : Moments :=
  uniform 8 fun y => bern p (observe true (y : Rat)) (observe false 0)

theorem uniPick_entry (p : Rat) (hp : 0 < p) : Reports (uniPick p) (9*p/2) p (9/2) := by
  simp [Reports, uniPick, uniform, bern, observe, Moments.scale, Moments.add, Moments.mean,
    List.range_succ]
  grind

/-- Fold the same counter and accumulator updates as the summation loop. -/
def triangular (n : Nat) : Nat :=
  (List.range n).foldl (fun total i => total + i + 1) 0

def sumSquares (n : Nat) : Nat :=
  ((List.range n).foldl (fun (s : Nat × Nat × Nat) _ =>
    let square := s.1 + s.2.1
    (square, s.2.1 + 2, s.2.2 + square)) (0, 1, 0)).2.2

def sumTriangles (n : Nat) : Nat :=
  ((List.range n).foldl (fun (s : Nat × Nat) i =>
    let tri := s.1 + i + 1
    (tri, s.2 + tri)) (0, 0)).2

theorem sumDiceRoll_entry :
    Reports (uniform 8 fun u => observe (u == 8) ((triangular u + u : Nat) : Rat))
      (11/2) (1/8) 44 := by cbv; decide

theorem sqrDiceRoll_entry :
    Reports (uniform 8 fun u => observe (u == 8) (sumSquares u : Rat))
      (51/2) (1/8) 204 := by cbv; decide

theorem faceDiceRoll_entry :
    Reports (uniform 8 fun y => observe (decide (y ≤ 3)) (9*(y : Rat)/16))
      (27/64) (3/8) (9/8) := by cbv; decide

theorem triangleSum_entry :
    Reports (uniform 9 fun u => observe (u == 9) (sumTriangles u : Rat))
      (55/3) (1/9) 165 := by cbv; decide

theorem constRat_entry :
    Reports (uniform 8 fun y => observe (y == 1) (18/8))
      (9/32) (1/8) (9/4) := by cbv; decide

theorem uniLeq_entry :
    Reports (uniform 8 fun y => uniform 8 fun z => observe (decide (y ≤ z)) (y : Rat))
      (15/8) (9/16) (10/3) := by cbv; decide

/-- Enumerate terminating paths from up to n loop iterations. The all-tails
    continuation is unfinished at the cutoff and contributes no return. -/
def unrollPaths {State : Type} (p : Rat) (head : State → List Path) (tail : State → State) :
    Nat → State → List Path
  | 0, _ => []
  | n+1, state => bernPaths p (head state) (unrollPaths p head tail n (tail state))

theorem unrollPaths_moments {State : Type} (p : Rat) (head : State → List Path)
    (tail : State → State) (n : Nat) (state : State) :
    pathMoments (acceptedPaths (unrollPaths p head tail n state)) =
      unroll p (fun s => pathMoments (acceptedPaths (head s))) tail (fun _ => ⟨0, 0⟩) n state := by
  induction n generalizing state with
  | zero => rfl
  | succ n ih =>
    rw [unrollPaths, bern_conditions, ih]
    rfl

theorem unrollPaths_remainder {State : Type} (p : Rat) (head : State → List Path)
    (tail : State → State) (inv : State → Moments)
    (step : ∀ s, inv s = bern p (pathMoments (acceptedPaths (head s))) (inv (tail s)))
    (n : Nat) (state : State) :
    inv state = (pathMoments (acceptedPaths (unrollPaths p head tail n state))).add
      ((inv (tailState tail n state)).scale ((1-p)^n)) := by
  rw [unrollPaths_moments, ← unroll_cutoff, unroll_with_invariant p _ tail inv step]

def evenGeo0Head (t : Nat) : List Path :=
  observePath (decide ((t+1) % 2 = 0)) ((t+1 : Nat) : Rat)

theorem evenGeo0Paths_remainder (p : Rat) (hp : 0 < p) (hp' : p < 1) (n t : Nat) :
    evenGeo0AtCount p t =
      (pathMoments (acceptedPaths (unrollPaths p evenGeo0Head Nat.succ n t))).add
        ((evenGeo0AtCount p (tailState Nat.succ n t)).scale ((1-p)^n)) := by
  apply unrollPaths_remainder
  intro s
  simpa only [evenGeo0Head, observe_filters, ← evenGeo0Exit.eq_1] using
    evenGeo0_count_step p hp hp' s

def evenFailuresHead (scale : Rat) (t : Nat) : List Path :=
  observePath (decide (t % 2 = 0)) (scale * (t : Rat))

def evenFailuresAtCount (p scale : Rat) (t : Nat) : Moments :=
  evenFailures p (t : Rat) scale (decide (t % 2 = 0))

/-- The scale is one for EvenGeo1 and two for Step2Even. -/
theorem evenFailuresPaths_remainder (p scale : Rat) (hp : 0 < p) (hp' : p ≤ 1) (n t : Nat) :
    evenFailuresAtCount p scale t =
      (pathMoments (acceptedPaths (unrollPaths p (evenFailuresHead scale) Nat.succ n t))).add
        ((evenFailuresAtCount p scale (tailState Nat.succ n t)).scale ((1-p)^n)) := by
  apply unrollPaths_remainder
  intro s
  simpa [evenFailuresAtCount, evenFailuresHead, observe_filters, parity_after_increment] using
    evenFailures_step p (s : Rat) scale (decide (s % 2 = 0)) hp hp'

def geo1PlusHead (t : Nat) : List Path :=
  bernPaths (1/2) (observePath true ((t : Rat)+2)) (observePath false 0)

theorem geo1PlusPaths_remainder (p : Rat) (hp : 0 < p) (n t : Nat) :
    geo1Plus p (t : Rat) =
      (pathMoments (acceptedPaths (unrollPaths p geo1PlusHead Nat.succ n t))).add
        ((geo1Plus p ((tailState Nat.succ n t : Nat) : Rat)).scale ((1-p)^n)) := by
  apply unrollPaths_remainder (inv := fun s : Nat => geo1Plus p (s : Rat))
  intro s
  simpa [geo1PlusHead, bern_conditions, observe_filters, geo1PlusExit] using
    geo1Plus_step p (s : Rat) hp

/-- Rational epsilon convergence, sufficient for the rational limits below. -/
def Converges (seq : Nat → Rat) (limit : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n ≥ N, limit - ε < seq n ∧ seq n < limit + ε

private theorem nat_above (x : Rat) : ∃ n : Nat, x < (n : Rat) := by
  let n := x.ceil.toNat
  have hc : x.ceil ≤ (n : Int) := by omega
  have h : x ≤ (n : Rat) := by
    exact Rat.le_trans Rat.le_ceil (by simpa only [Rat.intCast_natCast] using (Rat.intCast_le_intCast.mpr hc))
  exact ⟨n+1, by grind⟩

/-- The expected duration of the fair game, defined as the limit of
the cutoff expectations, is exactly i times the distance to the target. -/
theorem GamblersRuin.expected_duration (target i : Nat) (hi : i ≤ target) :
    Converges (fun n => GamblersRuin.duration target n i)
      ((i : Rat) * (target - (i : Rat))) := by
  intro ε hε
  let c := (target : Rat) * target
  let v := GamblersRuin.potential target i
  obtain ⟨N, hN⟩ := nat_above (c * v / ε)
  refine ⟨N, ?_⟩
  intro n hn
  have upper := (Rat.div_lt_iff hε).mp hN
  have large := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hn)
    (Rat.le_of_lt hε)
  obtain ⟨_, gap, bound⟩ := GamblersRuin.cutoff_bound target n i hi
  have hc : 0 ≤ c := Rat.mul_nonneg (by grind) (by grind)
  have extra := Rat.mul_nonneg hc gap
  change v - ε < _ ∧ _ < v + ε
  by_cases close : v - GamblersRuin.duration target n i < ε
  · grind
  have contra := Rat.mul_le_mul_of_nonneg_left (show ε ≤ v - GamblersRuin.duration target n i by grind)
    (show 0 ≤ (n : Rat) by grind)
  grind

/-- The reciprocal linear bound comes from Bernoulli's inequality. -/
theorem geometric_linear_bound (r : Rat) (hr : 0 ≤ r) (hr' : r ≤ 1) (n : Nat) :
    (1 + (n : Rat)*(1-r)) * r^n ≤ 1 := by
  induction n with
  | zero => simp [Rat.pow_zero] <;> grind
  | succ n ih =>
    have hn : 0 ≤ (n : Rat) := by grind
    have hq : 0 ≤ 1-r := by grind
    have hs : 0 ≤ (1-r)*(1-r) + ((n : Rat)*(1-r))*(1-r) :=
      by
        have h₁ := Rat.mul_nonneg hq hq
        have h₂ := Rat.mul_nonneg (Rat.mul_nonneg hn hq) hq
        grind
    have hstep : (1 + ((n : Rat)+1)*(1-r)) * r ≤ 1 + (n : Rat)*(1-r) := by grind
    have hscaled := Rat.mul_le_mul_of_nonneg_right hstep (Rat.pow_nonneg (n := n) hr)
    rw [Rat.pow_succ, Rat.natCast_add]
    simp only [Rat.natCast_ofNat]
    grind

theorem geometric_vanishes (r : Rat) (hr : 0 ≤ r) (hr' : r < 1) :
    Converges (fun n => r^n) 0 := by
  intro ε hε
  have hq : 0 < 1-r := by grind
  obtain ⟨N,hN⟩ := nat_above (1/(ε*(1-r)))
  refine ⟨N, ?_⟩
  intro n hn
  have hεq := Rat.mul_pos hε hq
  have hN' := (Rat.div_lt_iff hεq).mp hN
  have hcast := Rat.natCast_le_natCast.mpr hn
  have hscaled := Rat.mul_le_mul_of_nonneg_right hcast (Rat.le_of_lt hεq)
  have hbound := geometric_linear_bound r hr (Rat.le_of_lt hr') n
  have hpow := Rat.pow_nonneg (n := n) hr
  have hd : 0 < 1 + (n : Rat)*(1-r) := by
    have := Rat.mul_nonneg (by grind : 0 ≤ (n : Rat)) (Rat.le_of_lt hq)
    grind
  have hlarge : 1 < ε * (1 + (n : Rat)*(1-r)) := by grind
  have hlt : r^n < ε := by
    apply (Rat.mul_lt_mul_left hd).mp
    grind
  exact ⟨by grind, by grind⟩

/-- Geometric decay dominates any sequence bounded in magnitude by a linear function. -/
theorem geometric_dominates_linear (q C : Rat) (hq : 0 ≤ q) (hq' : q < 1) (hC : 0 < C)
    (seq : Nat → Rat)
    (growth : ∀ n : Nat, -(C*((n : Rat)+1)) ≤ seq n ∧ seq n ≤ C*((n : Rat)+1)) :
    Converges (fun n => q^n * seq n) 0 := by
  let r : Rat := (1+q)/2
  have hr : 0 ≤ r := by dsimp [r]; grind
  have hr' : r < 1 := by dsimp [r]; grind
  have hd : 0 < 1-r := by grind
  have hqr : q ≤ r*r := by
    have hs := Rat.mul_nonneg (by grind : 0 ≤ 1-q) (by grind : 0 ≤ 1-q)
    dsimp [r]
    grind
  have hpow (n : Nat) : q^n ≤ r^n * r^n := by
    induction n with
    | zero => simp [Rat.pow_zero]
    | succ n ih =>
      rw [Rat.pow_succ, Rat.pow_succ]
      have h₁ := Rat.mul_le_mul_of_nonneg_right ih hq
      have h₂ := Rat.mul_le_mul_of_nonneg_left hqr
        (Rat.mul_nonneg (Rat.pow_nonneg (n := n) hr) (Rat.pow_nonneg (n := n) hr))
      grind
  have hK : 0 < C/(1-r) := by
    rw [Rat.div_def]
    exact Rat.mul_pos hC (Rat.inv_pos.mpr hd)
  intro ε hε
  have htol : 0 < ε/(C/(1-r)) := by
    rw [Rat.div_def]
    exact Rat.mul_pos hε (Rat.inv_pos.mpr hK)
  obtain ⟨N, hN⟩ := geometric_vanishes r hr hr' _ htol
  refine ⟨N, ?_⟩
  intro n hn
  have hrn := Rat.pow_nonneg (n := n) hr
  have hqn := Rat.pow_nonneg (n := n) hq
  have hcoef : 0 ≤ C*((n : Rat)+1) := Rat.mul_nonneg (Rat.le_of_lt hC) (by grind)
  have hlinear := geometric_linear_bound r hr (by grind) n
  have hbound : ((n : Rat)+1)*r^n*(1-r) ≤ 1 := by
    have h₁ := Rat.mul_le_mul_of_nonneg_right
      (show ((n : Rat)+1)*(1-r) ≤ 1+(n : Rat)*(1-r) by grind) hrn
    grind
  have hbound' : ((n : Rat)+1)*r^n ≤ 1/(1-r) := by
    have hinv := Rat.inv_pos.mpr hd
    have h₂ := Rat.mul_le_mul_of_nonneg_right hbound (Rat.le_of_lt hinv)
    have hcancel := Rat.mul_inv_cancel (1-r) (by grind)
    rw [Rat.div_def]
    grind
  have hupper := Rat.mul_le_mul_of_nonneg_left (growth n).2 hqn
  have hlower := Rat.mul_le_mul_of_nonneg_left (growth n).1 hqn
  have hsplit := Rat.mul_le_mul_of_nonneg_right (hpow n) hcoef
  have hscale := Rat.mul_le_mul_of_nonneg_left hbound' (Rat.mul_nonneg hrn (Rat.le_of_lt hC))
  have hsmall := (Rat.lt_div_iff hK).mp (show r^n < ε/(C/(1-r)) by have h := (hN n hn).2; grind)
  rw [Rat.div_def] at hscale
  rw [Rat.div_def] at hsmall
  grind

/-- Either of two affine expressions has at most linear growth. This covers
    coefficients selected by parity as well as constant acceptance probabilities. -/
theorem two_affine_growth (seq : Nat → Rat) (a b c d : Rat)
    (forms : ∀ n : Nat, seq n = a*(n : Rat)+b ∨ seq n = c*(n : Rat)+d) :
    ∃ C : Rat, 0 < C ∧
      ∀ n : Nat, -(C*((n : Rat)+1)) ≤ seq n ∧ seq n ≤ C*((n : Rat)+1) := by
  let C : Rat := 1 + max a (-a) + max b (-b) + max c (-c) + max d (-d)
  have hC : 0 < C := by dsimp [C]; grind
  have hA : -C ≤ a ∧ a ≤ C ∧ -C ≤ b ∧ b ≤ C := by dsimp [C]; grind
  have hB : -C ≤ c ∧ c ≤ C ∧ -C ≤ d ∧ d ≤ C := by dsimp [C]; grind
  refine ⟨C, hC, ?_⟩
  intro n
  have hn : 0 ≤ (n : Rat) := by grind
  rcases forms n with h | h
  · rw [h]
    have hlo := Rat.mul_le_mul_of_nonneg_right hA.1 hn
    have hhi := Rat.mul_le_mul_of_nonneg_right hA.2.1 hn
    grind
  · rw [h]
    have hlo := Rat.mul_le_mul_of_nonneg_right hB.1 hn
    have hhi := Rat.mul_le_mul_of_nonneg_right hB.2.1 hn
    grind

def TwoAffine (seq : Nat → Rat) : Prop :=
  ∃ a b c d : Rat, ∀ n : Nat, seq n = a*(n : Rat)+b ∨ seq n = c*(n : Rat)+d

theorem projected_remainder_converges (q : Rat) (hq : 0 ≤ q) (hq' : q < 1)
    (prefixMoment residual : Nat → Rat) (limit : Rat) (growth : TwoAffine residual)
    (equation : ∀ n, limit = prefixMoment n + q^n * residual n) :
    Converges prefixMoment limit := by
  obtain ⟨a,b,c,d,forms⟩ := growth
  obtain ⟨C,hC,bound⟩ := two_affine_growth residual a b c d forms
  intro ε hε
  obtain ⟨N,hN⟩ := geometric_dominates_linear q C hq hq' hC residual bound ε hε
  exact ⟨N, fun n hn => by have h := hN n hn; have he := equation n; grind⟩

theorem tailState_succ (n t : Nat) : tailState Nat.succ n t = t+n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [tailState, ih]; omega

/-- The bounded accepted numerator and denominator converge to the stated
    invariant moments for the actual paths generated by the loop model. -/
theorem path_limits (p : Rat) (hp : 0 < p) (hp' : p ≤ 1)
    (head : Nat → List Path) (inv : Nat → Moments)
    (remainder : ∀ n t, inv t =
      (pathMoments (acceptedPaths (unrollPaths p head Nat.succ n t))).add
        ((inv (tailState Nat.succ n t)).scale ((1-p)^n)))
    (numGrowth : TwoAffine (fun n => (inv n).numerator))
    (massGrowth : TwoAffine (fun n => (inv n).mass)) :
    Converges (fun n => (pathMoments (acceptedPaths (unrollPaths p head Nat.succ n 0))).numerator)
        (inv 0).numerator ∧
      Converges (fun n => (pathMoments (acceptedPaths (unrollPaths p head Nat.succ n 0))).mass)
        (inv 0).mass := by
  constructor
  · apply projected_remainder_converges (1-p) (by grind) (by grind) _ _ _ numGrowth
    intro n
    have h := congrArg Moments.numerator (remainder n 0)
    simpa [Moments.add, Moments.scale, tailState_succ] using h
  · apply projected_remainder_converges (1-p) (by grind) (by grind) _ _ _ massGrowth
    intro n
    have h := congrArg Moments.mass (remainder n 0)
    simpa [Moments.add, Moments.scale, tailState_succ] using h

theorem evenGeo0_path_limits (p : Rat) (hp : 0 < p) (hp' : p < 1) :
    Converges (fun n =>
      (pathMoments (acceptedPaths (unrollPaths p evenGeo0Head Nat.succ n 0))).numerator)
      (2*(1-p)/(p*(2-p)^2)) ∧
    Converges (fun n =>
      (pathMoments (acceptedPaths (unrollPaths p evenGeo0Head Nat.succ n 0))).mass)
      ((1-p)/(2-p)) := by
  have growthA : TwoAffine (fun n => (evenGeo0AtCount p n).numerator) := by
    refine ⟨(1-p)/(2-p), 2*(1-p)/(p*(2-p)^2), 1/(2-p), (1+(1-p)^2)/(p*(2-p)^2), ?_⟩
    intro n
    by_cases h : n % 2 = 0 <;> simp [evenGeo0AtCount, evenGeo0, h] <;> grind
  have growthB : TwoAffine (fun n => (evenGeo0AtCount p n).mass) := by
    refine ⟨0, (1-p)/(2-p), 0, 1/(2-p), ?_⟩
    intro n
    by_cases h : n % 2 = 0 <;> simp [evenGeo0AtCount, evenGeo0, h] <;> grind
  have limits := path_limits p hp (Rat.le_of_lt hp') evenGeo0Head (evenGeo0AtCount p)
    (evenGeo0Paths_remainder p hp hp') growthA growthB
  obtain ⟨entry, _⟩ := evenGeo0_entry p hp hp'
  change evenGeo0AtCount p 0 = _ at entry
  rw [entry] at limits
  exact limits

/-- If the accepted mass has a positive limit, the normalized mean converges
    to the quotient of the limiting accepted moments. -/
theorem conditional_mean_converges (num mass : Nat → Rat) (a b : Rat) (hb : 0 < b)
    (haLim : Converges num a) (hbLim : Converges mass b) :
    Converges (fun n => num n / mass n) (a/b) := by
  let r := a/b
  let K : Rat := 1 + max r (-r)
  have hK : 0 < K := by dsimp [K]; grind
  have hr : -K ≤ r ∧ r ≤ K := by dsimp [K]; grind
  have har : r*b = a := Rat.div_mul_cancel (by grind)
  intro ε hε
  have hεb := Rat.mul_pos hε hb
  let δ : Rat := ε*b/4
  let η : Rat := min (b/2) (δ/K)
  have hδ : 0 < δ := by dsimp [δ]; grind
  have hη : 0 < η := by
    have hdK : 0 < δ/K := by
      rw [Rat.div_def]
      exact Rat.mul_pos hδ (Rat.inv_pos.mpr hK)
    dsimp [η]
    grind
  obtain ⟨Na,hNa⟩ := haLim δ hδ
  obtain ⟨Nb,hNb⟩ := hbLim η hη
  refine ⟨max Na Nb, ?_⟩
  intro n hn
  have hnum := hNa n (by omega)
  have hmass := hNb n (by omega)
  have hhalf : b/2 < mass n := by dsimp [η] at hmass; grind
  have hbpos : 0 < mass n := by grind
  have het : η*K ≤ δ := by
    have hle : η ≤ δ/K := by dsimp [η]; grind
    have hm := Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt hK)
    rw [Rat.div_mul_cancel (by grind : K ≠ 0)] at hm
    exact hm
  have herr : -(η*K) ≤ r*(mass n-b) ∧ r*(mass n-b) ≤ η*K := by
    by_cases h : 0 ≤ r
    · have hlu := Rat.mul_le_mul_of_nonneg_left (show mass n-b ≤ η by grind) h
      have hll := Rat.mul_le_mul_of_nonneg_left (show -η ≤ mass n-b by grind) h
      have hu := Rat.mul_le_mul_of_nonneg_right hr.2 (Rat.le_of_lt hη)
      grind
    · have hpos : 0 ≤ -r := by grind
      have hlu := Rat.mul_le_mul_of_nonneg_left (show mass n-b ≤ η by grind) hpos
      have hll := Rat.mul_le_mul_of_nonneg_left (show -η ≤ mass n-b by grind) hpos
      have hu := Rat.mul_le_mul_of_nonneg_right (show -r ≤ K by grind) (Rat.le_of_lt hη)
      grind
  have hsep := Rat.mul_lt_mul_of_pos_left hhalf hε
  change r-ε < num n/mass n ∧ num n/mass n < r+ε
  rw [Rat.lt_div_iff hbpos, Rat.div_lt_iff hbpos]
  dsimp [δ] at hnum het
  grind

theorem evenGeo0_conditional_mean_limit (p : Rat) (hp : 0 < p) (hp' : p < 1) :
    Converges (fun n =>
      (pathMoments (acceptedPaths (unrollPaths p evenGeo0Head Nat.succ n 0))).mean)
      (2/(p*(2-p))) := by
  obtain ⟨ha,hb⟩ := evenGeo0_path_limits p hp hp'
  obtain ⟨he,hpos,hm⟩ := evenGeo0_entry p hp hp'
  rw [he] at hpos hm
  rw [← hm]
  exact conditional_mean_converges _ _ _ _ hpos ha hb

/-- Beyond a finite cutoff the observation can be normalized, and its actual
    normalized path expectation is within any prescribed positive tolerance. -/
def ConditionedConverges (paths : Nat → List Path) (limit : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n ≥ N, ∃ normalized,
    condition (paths n) = some normalized ∧
    (pathMoments normalized).mass = 1 ∧
    limit-ε < (pathMoments normalized).numerator ∧
    (pathMoments normalized).numerator < limit+ε

theorem normalized_paths_converge (paths : Nat → List Path) (a b : Rat) (hb : 0 < b)
    (haLim : Converges (fun n => (pathMoments (acceptedPaths (paths n))).numerator) a)
    (hbLim : Converges (fun n => (pathMoments (acceptedPaths (paths n))).mass) b) :
    ConditionedConverges paths (a/b) := by
  intro ε hε
  obtain ⟨Nm,hm⟩ := hbLim (b/2) (by grind)
  obtain ⟨Nr,hr⟩ := conditional_mean_converges _ _ a b hb haLim hbLim ε hε
  refine ⟨max Nm Nr, ?_⟩
  intro n hn
  have hm' := (hm n (by omega)).1
  have hpos : 0 < (pathMoments (acceptedPaths (paths n))).mass := by grind
  obtain ⟨normalized,hc,hν⟩ := condition_positive (paths n) hpos
  have hr' := hr n (by omega)
  refine ⟨normalized, hc, ?_⟩
  rw [hν]
  exact ⟨rfl, hr'⟩

theorem evenGeo0_normalized_paths_limit (p : Rat) (hp : 0 < p) (hp' : p < 1) :
    ConditionedConverges (fun n => unrollPaths p evenGeo0Head Nat.succ n 0) (2/(p*(2-p))) := by
  obtain ⟨ha,hb⟩ := evenGeo0_path_limits p hp hp'
  obtain ⟨he,hpos,hm⟩ := evenGeo0_entry p hp hp'
  rw [he] at hpos hm
  rw [← hm]
  exact normalized_paths_converge _ _ _ hpos ha hb

theorem evenFailures_path_limits (p scale : Rat) (hp : 0 < p) (hp' : p ≤ 1) :
    let paths := fun n => unrollPaths p (evenFailuresHead scale) Nat.succ n 0
    Converges (fun n => (pathMoments (acceptedPaths (paths n))).numerator)
      (evenFailuresAtCount p scale 0).numerator ∧
    Converges (fun n => (pathMoments (acceptedPaths (paths n))).mass)
      (evenFailuresAtCount p scale 0).mass := by
  have growthA : TwoAffine (fun n => (evenFailuresAtCount p scale n).numerator) := by
    refine ⟨scale/(2-p), scale*(2*(1-p)^2/(p*(2-p)^2)),
      scale*(1-p)/(2-p), scale*((1-p)*(1+(1-p)^2)/(p*(2-p)^2)), ?_⟩
    intro n
    by_cases h : n % 2 = 0 <;> simp [evenFailuresAtCount, evenFailures, h] <;> grind
  have growthB : TwoAffine (fun n => (evenFailuresAtCount p scale n).mass) := by
    refine ⟨0, 1/(2-p), 0, (1-p)/(2-p), ?_⟩
    intro n
    by_cases h : n % 2 = 0 <;> simp [evenFailuresAtCount, evenFailures, h] <;> grind
  exact path_limits p hp hp' (evenFailuresHead scale) (evenFailuresAtCount p scale)
    (evenFailuresPaths_remainder p scale hp hp') growthA growthB

theorem evenGeo1_normalized_paths_limit (p : Rat) (hp : 0 < p) (hp' : p ≤ 1) :
    ConditionedConverges (fun n => unrollPaths p (evenFailuresHead 1) Nat.succ n 0)
      (2*(1-p)^2/(p*(2-p))) := by
  obtain ⟨ha,hb⟩ := evenFailures_path_limits p 1 hp hp'
  obtain ⟨_,hpos,hm⟩ := evenGeo1_entry p hp hp'
  rw [← hm]
  exact normalized_paths_converge _ _ _ hpos ha hb

theorem step2Even_normalized_paths_limit (p : Rat) (hp : 0 < p) (hp' : p ≤ 1) :
    ConditionedConverges (fun n => unrollPaths p (evenFailuresHead 2) Nat.succ n 0)
      (4*(1-p)^2/(p*(2-p))) := by
  obtain ⟨ha,hb⟩ := evenFailures_path_limits p 2 hp hp'
  obtain ⟨_,hpos,hm⟩ := step2Even_entry p hp hp'
  rw [← hm]
  exact normalized_paths_converge _ _ _ hpos ha hb

theorem geo1Plus_normalized_paths_limit (p : Rat) (hp : 0 < p) (hp' : p ≤ 1) :
    ConditionedConverges (fun n => unrollPaths p geo1PlusHead Nat.succ n 0) ((1+p)/p) := by
  have growthA : TwoAffine (fun n => (geo1Plus p (n : Rat)).numerator) := by
    refine ⟨1/2, 1+(1-p)/(2*p), 0, 0, fun n => Or.inl ?_⟩
    simp [geo1Plus]
    grind
  have growthB : TwoAffine (fun n => (geo1Plus p (n : Rat)).mass) := by
    refine ⟨0, 1/2, 0, 0, fun n => Or.inl ?_⟩
    simp [geo1Plus]
    grind
  obtain ⟨ha,hb⟩ := path_limits p hp hp' geo1PlusHead (fun n => geo1Plus p (n : Rat))
    (geo1PlusPaths_remainder p hp) growthA growthB
  obtain ⟨_,hpos,hm⟩ := geo1Plus_entry p hp
  rw [← hm]
  exact normalized_paths_converge _ _ _ hpos ha hb

/-- A geometric waiting loop terminates with probability tending to one.
    The result uses the original path mass before any observation. -/
theorem geometric_termination (p : Rat) (hp : 0 < p) (hp' : p ≤ 1) :
    Converges (fun n => (pathMoments
      (unrollPaths p (fun _ : Nat => observePath true 1) Nat.succ n 0)).mass) 1 := by
  have rawAccepted (n t : Nat) :
      acceptedPaths (unrollPaths p (fun _ : Nat => observePath true 1) Nat.succ n t) =
        unrollPaths p (fun _ : Nat => observePath true 1) Nat.succ n t := by
    induction n generalizing t with
    | zero => rfl
    | succ n ih =>
      simp only [unrollPaths, bernPaths, acceptedPaths, List.filter_append]
      change acceptedPaths ((observePath true 1).map (Path.reweight p)) ++
        acceptedPaths ((unrollPaths p (fun _ : Nat => observePath true 1) Nat.succ n t.succ).map
          (Path.reweight (1-p))) = _
      rw [acceptedPaths_reweight, acceptedPaths_reweight, ih]
      rfl
  have step (t : Nat) :
      (⟨1, 1⟩ : Moments) = bern p
        (pathMoments (acceptedPaths ((fun _ : Nat => observePath true 1) t))) ⟨1, 1⟩ := by
    simp [observe_filters, observe, bern, Moments.scale, Moments.add, Moments.mk.injEq]
    grind
  apply projected_remainder_converges (1-p) (by grind) (by grind) _ (fun _ => 1) 1
    ⟨0, 1, 0, 1, fun n => Or.inl (by grind)⟩
  intro n
  have h := congrArg Moments.mass (unrollPaths_remainder p
    (fun _ : Nat => observePath true 1) Nat.succ (fun _ => ⟨1, 1⟩) step n 0)
  simpa [rawAccepted, Moments.add, Moments.scale] using h

/-- Prepending an unused fair-coin wait preserves the limiting conditional
    distribution's mean for any suffix with positive acceptance mass. -/
theorem fair_wait_normalized_paths_limit (suffix : List Path)
    (hpos : 0 < (pathMoments (acceptedPaths suffix)).mass) :
    ConditionedConverges (fun n => unrollPaths (1/2) (fun _ : Nat => suffix) Nat.succ n 0)
      (pathMoments (acceptedPaths suffix)).mean := by
  let m := pathMoments (acceptedPaths suffix)
  have remainder := unrollPaths_remainder (1/2) (fun _ : Nat => suffix) Nat.succ
    (fun _ => m) (fun _ => (fairWait_step m).symm)
  have growth (v : Rat) : TwoAffine (fun _ => v) :=
    ⟨0, v, 0, v, fun n => Or.inl (by grind)⟩
  obtain ⟨ha,hb⟩ := path_limits (1/2) (by grind) (by grind) (fun _ => suffix)
    (fun _ => m) remainder (growth m.numerator) (growth m.mass)
  exact normalized_paths_converge _ _ _ hpos ha hb

/-- A finite path model has the stated accepted moments and normalized mean. -/
def ConditionedReports (paths : List Path) (a b ratio : Rat) : Prop :=
  pathMoments (acceptedPaths paths) = ⟨a,b⟩ ∧
    ∃ normalized, condition paths = some normalized ∧ pathMoments normalized = ⟨ratio,1⟩

theorem condition_reports (paths : List Path) (a b ratio : Rat)
    (h : Reports (pathMoments (acceptedPaths paths)) a b ratio) :
    ConditionedReports paths a b ratio := by
  obtain ⟨normalized, hc, hm⟩ := condition_positive paths h.2.1
  exact ⟨h.1, normalized, hc, by rw [hm, h.2.2]⟩

theorem evenGeo0_one_toss_undefined :
    condition (unrollPaths (1/2) evenGeo0Head Nat.succ 1 0) = none := by
  apply condition_zero
  cbv

theorem evenGeo0_two_toss_conditioned :
    ConditionedReports (unrollPaths (1/2) evenGeo0Head Nat.succ 2 0) (1/2) (1/4) 2 := by
  apply condition_reports
  cbv
  decide

def postBernPaths (p reward : Rat) : List Path :=
  bernPaths (1/2) (bernPaths p (observePath true reward) (observePath false 0))
    (observePath true 0)

theorem postBernM_conditioned (p M : Rat) (hp : 0 ≤ p) :
    ConditionedReports (postBernPaths p M) (M*p/2) ((1+p)/2) (M*p/(1+p)) := by
  apply condition_reports
  simpa only [postBernPaths, bern_conditions, observe_filters, postBern] using
    postBernM_entry p M hp

theorem scalePosCond_conditioned (p : Rat) (hp : 0 ≤ p) :
    ConditionedReports (postBernPaths p 5) (5*p/2) ((1+p)/2) (5*p/(1+p)) :=
  postBernM_conditioned p 5 hp

def bayes01Paths (p : Rat) : List Path :=
  bernPaths (1/2)
    (bernPaths p (bernPaths p (observePath true 0) (observePath true 1)) (observePath false 0))
    (observePath true 0)

theorem bayes01_conditioned (p : Rat) (hp : 0 ≤ p) :
    ConditionedReports (bayes01Paths p) (p*(1-p)/2) ((1+p)/2) (p*(1-p)/(1+p)) := by
  apply condition_reports
  simpa only [bayes01Paths, bern_conditions, observe_filters, bayes01] using bayes01_entry p hp

def mixRatPaths (a c : Rat) : List Path :=
  bernPaths (1/2)
    (bernPaths (a/max a c) (observePath true 1) (observePath false 0))
    (bernPaths (c/max a c) (observePath true 0) (observePath false 0))

theorem mixRat_conditioned (a c : Rat) (ha : 0 ≤ a) (hc : 0 ≤ c) (hs : 0 < a+c) :
    ConditionedReports (mixRatPaths a c) (a/(2*max a c)) ((a+c)/(2*max a c)) (a/(a+c)) := by
  apply condition_reports
  simpa only [mixRatPaths, bern_conditions, observe_filters, mixRat] using
    mixRat_entry a c ha hc hs

def pickMulPaths (p : Rat) : List Path :=
  bernPaths (1/2) (bernPaths p (observePath true 12) (observePath true 0)) (observePath false 0)

theorem pickMul_conditioned (p : Rat) :
    ConditionedReports (pickMulPaths p) (6*p) (1/2) (12*p) := by
  apply condition_reports
  simpa only [pickMulPaths, bern_conditions, observe_filters, pickMul] using pickMul_entry p

def uniPickPaths (p : Rat) : List Path :=
  uniformPaths 8 fun y => bernPaths p (observePath true (y : Rat)) (observePath false 0)

theorem uniPick_conditioned (p : Rat) (hp : 0 < p) :
    ConditionedReports (uniPickPaths p) (9*p/2) p (9/2) := by
  apply condition_reports
  simpa only [uniPickPaths, uniform_conditions, bern_conditions, observe_filters, uniPick] using
    uniPick_entry p hp

theorem sumDiceRoll_conditioned :
    ConditionedReports (uniformPaths 8 fun u =>
      observePath (u == 8) ((triangular u + u : Nat) : Rat)) (11/2) (1/8) 44 := by
  apply condition_reports
  simpa only [uniform_conditions, observe_filters] using sumDiceRoll_entry

theorem sqrDiceRoll_conditioned :
    ConditionedReports (uniformPaths 8 fun u => observePath (u == 8) (sumSquares u : Rat))
      (51/2) (1/8) 204 := by
  apply condition_reports
  simpa only [uniform_conditions, observe_filters] using sqrDiceRoll_entry

theorem faceDiceRoll_conditioned :
    ConditionedReports (uniformPaths 8 fun y => observePath (decide (y ≤ 3)) (9*(y : Rat)/16))
      (27/64) (3/8) (9/8) := by
  apply condition_reports
  simpa only [uniform_conditions, observe_filters] using faceDiceRoll_entry

theorem triangleSum_conditioned :
    ConditionedReports (uniformPaths 9 fun u => observePath (u == 9) (sumTriangles u : Rat))
      (55/3) (1/9) 165 := by
  apply condition_reports
  simpa only [uniform_conditions, observe_filters] using triangleSum_entry

theorem constRat_conditioned :
    ConditionedReports (uniformPaths 8 fun y => observePath (y == 1) (18/8))
      (9/32) (1/8) (9/4) := by
  apply condition_reports
  simpa only [uniform_conditions, observe_filters] using constRat_entry

theorem uniLeq_conditioned :
    ConditionedReports (uniformPaths 8 fun y => uniformPaths 8 fun z =>
      observePath (decide (y ≤ z)) (y : Rat)) (15/8) (9/16) (10/3) := by
  apply condition_reports
  simpa only [uniform_conditions, observe_filters] using uniLeq_entry

end ProbBMC

open Lean Elab Command in
/-- Report kernel-checked declarations and direct dependencies within this file. -/
elab "#proof_debug " names:ident+ : command => do
  let env ← getEnv
  let audited := names.map (fun ident => `ProbBMC ++ ident.getId)
  for (ident, name) in names.zip audited do
    let some (.thmInfo info) := env.find? name
      | throwErrorAt ident "expected a checked benchmark theorem"
    let axioms ← collectAxioms name
    if axioms.any (fun axiomName => axiomName != `propext && axiomName != `Quot.sound &&
        axiomName != `Classical.choice) then
      throwErrorAt ident "unexpected axioms in {name}: {axioms}"
    logInfo m!"[Lean] proven {name}"
    for dependency in info.value.getUsedConstants do
      if audited.contains dependency then
        logInfo m!"[Lean] {name} uses {dependency}"

#proof_debug pathMoments_reweight condition_zero condition_positive conditioned_path_origin observe_filters
  pathMoments_append acceptedPaths_reweight bern_conditions uniform_conditions evenGeo0_step parity_after_increment evenGeo0_printed_candidates_fail
  evenFailures_step unroll_with_invariant unroll_cutoff evenGeo0_count_step evenGeo0_unroll
  evenGeo0_bounded_with_remainder geo1Plus_step fairWait_step
  evenGeo0_entry evenGeo1_entry geo1Plus_entry postBernM_entry uniPick_entry sumDiceRoll_entry
  sqrDiceRoll_entry faceDiceRoll_entry mixRat_entry bayes01_entry step2Even_entry pickMul_entry
  scalePosCond_entry triangleSum_entry constRat_entry uniLeq_entry
  unrollPaths_moments unrollPaths_remainder evenGeo0Paths_remainder
  evenFailuresPaths_remainder geo1PlusPaths_remainder condition_reports
  evenGeo0_one_toss_undefined evenGeo0_two_toss_conditioned
  geometric_linear_bound geometric_vanishes geometric_dominates_linear
  two_affine_growth projected_remainder_converges tailState_succ path_limits evenGeo0_path_limits
  conditional_mean_converges evenGeo0_conditional_mean_limit normalized_paths_converge
  evenGeo0_normalized_paths_limit evenFailures_path_limits evenGeo1_normalized_paths_limit
  step2Even_normalized_paths_limit geo1Plus_normalized_paths_limit
  geometric_termination fair_wait_normalized_paths_limit
  postBernM_conditioned scalePosCond_conditioned bayes01_conditioned mixRat_conditioned
  pickMul_conditioned uniPick_conditioned sumDiceRoll_conditioned sqrDiceRoll_conditioned
  faceDiceRoll_conditioned triangleSum_conditioned constRat_conditioned uniLeq_conditioned
