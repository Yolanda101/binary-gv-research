import Std

/-! Research companion. From the project directory run: make lean
The open converse is stated only as a definition. -/

/-!
# The finite binary Gilbert bound

This file proves `gilbertBound` for every positive minimum distance.
The volume parameter counts words at distance strictly less than the
minimum distance. The result is the achievability half of the coding
problem. The conjectured unrestricted asymptotic converse is open.
-/

namespace BinaryGilbert

/-- A binary word of length `n`. -/
def Word : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × Word n

/-- Hamming distance. -/
def dist : (n : Nat) → Word n → Word n → Nat
  | 0, _, _ => 0
  | n + 1, x, y =>
    if x.1 = y.1 then dist n x.2 y.2 else dist n x.2 y.2 + 1

theorem distSelf (n : Nat) (x : Word n) : dist n x x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dist, ih]

theorem distSymm (n : Nat) (x y : Word n) : dist n x y = dist n y x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases x with ⟨a, u⟩
    rcases y with ⟨b, v⟩
    cases a <;> cases b <;> simp [dist, ih u v]

/-- Sum a natural-valued function over the binary cube. -/
def cubeSum : (n : Nat) → (Word n → Nat) → Nat
  | 0, f => f ()
  | n + 1, f =>
    cubeSum n (fun x => f (false, x)) + cubeSum n (fun x => f (true, x))

theorem cubeSumZero (n : Nat) : cubeSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cubeSum, ih]

theorem cubeSumOne (n : Nat) : cubeSum n (fun _ => 1) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cubeSum, ih, Nat.pow_succ, Nat.mul_two]

theorem cubeSumAdd (n : Nat) (f g : Word n → Nat) :
    cubeSum n (fun x => f x + g x) = cubeSum n f + cubeSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cubeSum]
    rw [ih (fun x => f (false, x)) (fun x => g (false, x))]
    rw [ih (fun x => f (true, x)) (fun x => g (true, x))]
    omega

theorem cubeSumMono (n : Nat) (f g : Word n → Nat)
    (h : ∀ x, f x ≤ g x) : cubeSum n f ≤ cubeSum n g := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    exact Nat.add_le_add
      (ih _ _ (fun x => h (false, x))) (ih _ _ (fun x => h (true, x)))

/-- Volume of a Hamming ball of strict radius `d`. Equivalently this
is the sum of the first `d` binomial coefficients in row `n`. -/
def ballVolume : Nat → Nat → Nat
  | 0, d => if 0 < d then 1 else 0
  | _ + 1, 0 => 0
  | n + 1, d + 1 => ballVolume n (d + 1) + ballVolume n d

/-- Each center has the same ball volume. -/
theorem ballSize (n d : Nat) (c : Word n) :
    cubeSum n (fun x => if dist n c x < d then 1 else 0) = ballVolume n d := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rcases c with ⟨a, u⟩
    cases d with
    | zero => simp [ballVolume, cubeSumZero]
    | succ d =>
      have cancel (v w : Nat) : v + 1 < w + 1 ↔ v < w := by omega
      cases a with
      | false =>
        change cubeSum n (fun x => if dist n u x < d + 1 then 1 else 0) +
          cubeSum n (fun x => if dist n u x + 1 < d + 1 then 1 else 0) =
          ballVolume n (d + 1) + ballVolume n d
        simp only [cancel, ih]
      | true =>
        change cubeSum n (fun x => if dist n u x + 1 < d + 1 then 1 else 0) +
          cubeSum n (fun x => if dist n u x < d + 1 then 1 else 0) =
          ballVolume n (d + 1) + ballVolume n d
        simp only [cancel, ih]
        omega

/-- Enumerate the entire cube. -/
def words : (n : Nat) → List (Word n)
  | 0 => [()]
  | n + 1 =>
    (words n).map (fun x => (false, x)) ++ (words n).map (fun x => (true, x))

theorem memWords (n : Nat) (x : Word n) : x ∈ words n := by
  induction n with
  | zero => cases x; simp [words]
  | succ n ih =>
    rcases x with ⟨b, u⟩
    cases b with
    | false =>
      apply List.mem_append.mpr
      exact Or.inl (List.mem_map.mpr ⟨u, ih u, rfl⟩)
    | true =>
      apply List.mem_append.mpr
      exact Or.inr (List.mem_map.mpr ⟨u, ih u, rfl⟩)

/-- All pairs of distinct *positions* have distance at least `d`.
When `d > 0`, this also excludes repeated words. -/
def Separated (n d : Nat) (code : List (Word n)) : Prop :=
  code.Pairwise (fun a b => d ≤ dist n a b)

def Covered (n d : Nat) (code : List (Word n)) (x : Word n) : Prop :=
  ∃ c ∈ code, dist n c x < d

private theorem coveredCons {n d : Nat} {code : List (Word n)}
    {x : Word n} (h : Covered n d code x) (z : Word n) :
    Covered n d (z :: code) x := by
  obtain ⟨c, hc, hcx⟩ := h
  exact ⟨c, List.mem_cons.mpr (Or.inr hc), hcx⟩

/-- Greedy selection gives a separated code covering the input list. -/
theorem greedyCover (n d : Nat) (hd : 0 < d) (xs : List (Word n)) :
    ∃ code : List (Word n), Separated n d code ∧
      ∀ x ∈ xs, Covered n d code x := by
  classical
  induction xs with
  | nil =>
    exact ⟨[], List.Pairwise.nil, by simp⟩
  | cons a xs ih =>
    obtain ⟨cs, sep, cov⟩ := ih
    by_cases ha : Covered n d cs a
    · refine ⟨cs, sep, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · simpa [h] using ha
      · exact cov x h
    · refine ⟨a :: cs, List.Pairwise.cons ?_ sep, ?_⟩
      · intro b hb
        have hba : ¬ dist n b a < d := fun h => ha ⟨b, hb, h⟩
        rw [distSymm n a b]
        omega
      · intro x hx
        rcases List.mem_cons.mp hx with h | h
        · subst x
          exact ⟨a, by simp, by simpa [distSelf] using hd⟩
        · exact coveredCons (cov x h) a

/-- Number of balls covering a word, with multiplicity. -/
def multiplicity (n d : Nat) : List (Word n) → Word n → Nat
  | [], _ => 0
  | c :: cs, x => (if dist n c x < d then 1 else 0) + multiplicity n d cs x

private theorem coveredPositive (n d : Nat) (cs : List (Word n)) (x : Word n)
    (h : Covered n d cs x) : 1 ≤ multiplicity n d cs x := by
  induction cs with
  | nil => obtain ⟨c, hc, _⟩ := h; cases hc
  | cons a cs ih =>
    obtain ⟨c, hc, hcx⟩ := h
    rcases List.mem_cons.mp hc with heq | hc
    · subst c
      simp [multiplicity, hcx]
    · have hp := ih ⟨c, hc, hcx⟩
      simp only [multiplicity]
      omega

private theorem sumMultiplicity (n d : Nat) (cs : List (Word n)) :
    cubeSum n (multiplicity n d cs) = cs.length * ballVolume n d := by
  induction cs with
  | nil => simpa [multiplicity] using cubeSumZero n
  | cons a cs ih =>
    change cubeSum n (fun x =>
      (if dist n a x < d then 1 else 0) + multiplicity n d cs x) =
      (cs.length + 1) * ballVolume n d
    rw [cubeSumAdd, ballSize, ih, Nat.succ_mul]
    omega

/-- The unrestricted finite binary Gilbert lower bound, with a separated
code as witness. The union of its balls of strict radius `d` covers the cube. -/
theorem gilbertBound (n d : Nat) (hd : 0 < d) :
    ∃ code : List (Word n), Separated n d code ∧
      (∀ x, Covered n d code x) ∧ 2 ^ n ≤ code.length * ballVolume n d := by
  obtain ⟨cs, sep, h⟩ := greedyCover n d hd (words n)
  have hcov (x : Word n) : Covered n d cs x := h x (memWords n x)
  refine ⟨cs, sep, hcov, ?_⟩
  calc
    2 ^ n = cubeSum n (fun _ => 1) := (cubeSumOne n).symm
    _ ≤ cubeSum n (multiplicity n d cs) :=
      cubeSumMono n _ _ (fun x => coveredPositive n d cs x (hcov x))
    _ = cs.length * ballVolume n d := sumMultiplicity n d cs

/-- The still-open asymptotic converse, expressed over natural numbers.
For fixed rational relative distance a/b in (0,1/2), put d = ceil(an/b).
For every t > 0 the finite Gilbert ratio |C| V(n,d-1) / 2^n should
eventually be at most 2^(n/t), uniformly over separated codes.
This proposition is deliberately a definition without a proof. -/
def AsymptoticGVTightness : Prop :=
  ∀ a b : Nat, 0 < a → 2 * a < b →
  ∀ t : Nat, 0 < t →
  ∃ N : Nat, ∀ n : Nat, N ≤ n →
    let d := (a * n + b - 1) / b
    ∀ code : List (Word n), Separated n d code →
      (code.length * ballVolume n d) ^ t ≤ 2 ^ (t * n + n)

end BinaryGilbert

/-!
# Collision counts for binary coordinate projections

For a list of codewords and any list of binary tests, `projection_collision`
bounds the number of ordered pairs in the same projected bin. Specializing
the tests to coordinate maps gives the finite projection inequality in the
binary Gilbert–Varshamov research note. All counts are natural numbers.
-/

namespace GVCollision

def mass : List Nat → Nat
  | [] => 0
  | a :: xs => a + mass xs

def energy : List Nat → Nat
  | [] => 0
  | a :: xs => a * a + energy xs

private theorem twice_product_le_squares (a b : Nat) :
    a * b + a * b ≤ a * a + b * b := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm k a]
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm k b]
    omega

private theorem scalar_estimate (a : Nat) (xs : List Nat) :
    a * mass xs + a * mass xs ≤ xs.length * (a * a) + energy xs := by
  induction xs with
  | nil => simp [mass, energy]
  | cons b xs ih =>
    have hb := twice_product_le_squares a b
    simp only [mass, energy, List.length_cons, Nat.mul_add,
      Nat.add_mul, Nat.one_mul, Nat.succ_mul]
    omega

private theorem rectangle_estimate (xs ys : List Nat) :
    mass xs * mass ys + mass xs * mass ys ≤
      xs.length * energy ys + ys.length * energy xs := by
  induction xs with
  | nil => simp [mass, energy]
  | cons a xs ih =>
    have ha := scalar_estimate a ys
    simp only [mass, energy, List.length_cons, Nat.add_mul,
      Nat.mul_add, Nat.one_mul, Nat.succ_mul]
    omega

theorem sum_square_le_length_energy (xs : List Nat) :
    mass xs * mass xs ≤ xs.length * energy xs := by
  have h := rectangle_estimate xs xs
  omega

private theorem mass_append (xs ys : List Nat) :
    mass (xs ++ ys) = mass xs + mass ys := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih => simp [mass, ih, Nat.add_assoc]

/-- Counts in all binary projection bins, including the empty bins. -/
def fibers {α : Type} : List (α → Bool) → List α → List Nat
  | [], xs => [xs.length]
  | p :: ps, xs =>
    fibers ps (xs.filter p) ++ fibers ps (xs.filter (fun x => !(p x)))

private theorem complementary_filter_lengths {α : Type} (p : α → Bool)
    (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [List.filter_cons, h] <;> omega

theorem fibers_mass {α : Type} (ps : List (α → Bool)) (xs : List α) :
    mass (fibers ps xs) = xs.length := by
  induction ps generalizing xs with
  | nil => simp [fibers, mass]
  | cons p ps ih =>
    simp only [fibers, mass_append, ih]
    exact complementary_filter_lengths p xs

theorem fibers_length {α : Type} (ps : List (α → Bool)) (xs : List α) :
    (fibers ps xs).length = 2 ^ ps.length := by
  induction ps generalizing xs with
  | nil => simp [fibers]
  | cons p ps ih =>
    simp [fibers, ih, Nat.pow_succ, Nat.mul_two]

/-- The number of ordered pairs in the same projected bin is at least
    the total number of pairs divided by the number of possible binary
    projection values. The statement avoids division and also permits an
    empty code, empty tests, repeated tests, and repeated words. -/
theorem projection_collision {α : Type} (ps : List (α → Bool)) (xs : List α) :
    xs.length * xs.length ≤ 2 ^ ps.length * energy (fibers ps xs) := by
  have h := sum_square_le_length_energy (fibers ps xs)
  rw [fibers_mass, fibers_length] at h
  exact h

end GVCollision

namespace GVCollision

/-- Summed collisions over masks. At each test, a discarded coordinate has
    weight `omitWeight` and a retained coordinate has weight `keep`. -/
def weightedPairs {α : Type} (keep omitWeight : Nat) :
    List (α → Bool) → List α → Nat
  | [], xs => xs.length * xs.length
  | p :: ps, xs =>
    omitWeight * weightedPairs keep omitWeight ps xs +
    keep * (weightedPairs keep omitWeight ps (xs.filter p) +
      weightedPairs keep omitWeight ps (xs.filter (fun x => !(p x))))

private theorem two_bin_bound {α : Type} (p : α → Bool) (xs : List α) :
    xs.length * xs.length ≤ 2 * (
      (xs.filter p).length * (xs.filter p).length +
      (xs.filter (fun x => !(p x))).length * (xs.filter (fun x => !(p x))).length) := by
  let u := (xs.filter p).length
  let v := (xs.filter (fun x => !(p x))).length
  have h := sum_square_le_length_energy [u, v]
  have huv : u + v = xs.length := complementary_filter_lengths p xs
  have h' : (u + v) * (u + v) ≤ 2 * (u * u + v * v) := by
    simpa [mass, energy] using h
  rw [huv] at h'
  exact h'

private theorem weighted_split (keep omitWeight q e : Nat) (h : q ≤ 2 * e) :
    (2 * omitWeight + keep) * q ≤ 2 * (omitWeight * q + keep * e) := by
  have hk := Nat.mul_le_mul_left keep h
  have swap : keep * (2 * e) = 2 * (keep * e) := by ac_rfl
  rw [swap] at hk
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_add]
  exact Nat.add_le_add_left hk _

private theorem distribute_weights (t a b x y : Nat) :
    t * (a * x + b * y) = a * (t * x) + b * (t * y) := by
  rw [Nat.mul_add]
  congr 1 <;> ac_rfl

/-- Integer form of the randomly retained-coordinate collision lower bound.
    Dividing by `2^m * (keep+omitWeight)^m * q^2` gives collision probability at
    least `((1+z)/2)^m`, where `z = omitWeight/(keep+omitWeight)` and `q` is the
    (nonzero) code size. The integer inequality also holds for zero weights. -/
theorem weighted_projection_collision {α : Type} (keep omitWeight : Nat)
    (ps : List (α → Bool)) (xs : List α) :
    (2 * omitWeight + keep) ^ ps.length * (xs.length * xs.length) ≤
      2 ^ ps.length * weightedPairs keep omitWeight ps xs := by
  induction ps generalizing xs with
  | nil => simp [weightedPairs]
  | cons p ps ih =>
    let q := xs.length * xs.length
    let ys := xs.filter p
    let zs := xs.filter (fun x => !(p x))
    let e := ys.length * ys.length + zs.length * zs.length
    let w := weightedPairs keep omitWeight ps xs
    let v := weightedPairs keep omitWeight ps ys + weightedPairs keep omitWeight ps zs
    let A := (2 * omitWeight + keep)^ps.length
    let B := 2^ps.length
    have hq : q ≤ 2 * e := two_bin_bound p xs
    have hx : A * q ≤ B * w := ih xs
    have hy : A * e ≤ B * v := by
      dsimp only [e, v]
      rw [Nat.mul_add, Nat.mul_add]
      exact Nat.add_le_add (ih ys) (ih zs)
    have hs : (2 * omitWeight + keep) * q ≤ 2 * (omitWeight * q + keep * e) :=
      weighted_split keep omitWeight q e hq
    have hall := Nat.add_le_add (Nat.mul_le_mul_left omitWeight hx)
      (Nat.mul_le_mul_left keep hy)
    change (2 * omitWeight + keep) ^ (ps.length + 1) * q ≤
      2 ^ (ps.length + 1) * (omitWeight * w + keep * v)
    rw [Nat.pow_succ, Nat.pow_succ]
    change (A * (2 * omitWeight + keep)) * q ≤ (B * 2) * (omitWeight * w + keep * v)
    calc
      _ = A * ((2 * omitWeight + keep) * q) := Nat.mul_assoc _ _ _
      _ ≤ A * (2 * (omitWeight * q + keep * e)) := Nat.mul_le_mul_left _ hs
      _ = 2 * (A * (omitWeight * q + keep * e)) := by ac_rfl
      _ = 2 * (omitWeight * (A * q) + keep * (A * e)) := by
        rw [distribute_weights A omitWeight keep q e]
      _ ≤ 2 * (omitWeight * (B * w) + keep * (B * v)) := Nat.mul_le_mul_left _ hall
      _ = 2 * (B * (omitWeight * w + keep * v)) := by
        rw [distribute_weights B omitWeight keep w v]
      _ = _ := by ac_rfl

end GVCollision

namespace GVCollision

/-- The actual input sublist with the specified sequence of test outcomes.
Successive filters preserve the original order and multiplicities. When the
pattern has the wrong length the output is empty. -/
def fiberWords {α : Type} : List (α → Bool) → List Bool → List α → List α
  | [], [], xs => xs
  | p :: ps, true :: bs, xs => fiberWords ps bs (xs.filter p)
  | p :: ps, false :: bs, xs => fiberWords ps bs (xs.filter (fun x => !(p x)))
  | _, _, _ => []

/-- Membership in the sublist is exactly membership in the input together
with agreement with the chosen pattern on every binary test. -/
theorem mem_fiberWords {α : Type} (ps : List (α → Bool)) (bs : List Bool)
    (xs : List α) (x : α) :
    x ∈ fiberWords ps bs xs ↔ x ∈ xs ∧ ps.map (fun p => p x) = bs := by
  induction ps generalizing bs xs with
  | nil => cases bs <;> simp [fiberWords]
  | cons p ps ih =>
    cases bs with
    | nil => simp [fiberWords]
    | cons b bs =>
      cases b <;> cases h : p x <;>
        simp [fiberWords, ih, List.mem_filter, h, and_assoc]

private theorem double_fiber_step (n r a s : Nat)
    (h₁ : n ≤ 2 * a) (h₂ : a ≤ 2 ^ r * s) : n ≤ 2 ^ (r + 1) * s := by
  calc
    n ≤ 2 * a := h₁
    _ ≤ 2 * (2 ^ r * s) := Nat.mul_le_mul_left 2 h₂
    _ = _ := by rw [Nat.pow_succ]; ac_rfl

/-- Successive filtering yields a genuine sublist, including multiplicities. -/
theorem fiberWords_sublist {α : Type} (ps : List (α → Bool)) (bs : List Bool)
    (xs : List α) : (fiberWords ps bs xs).Sublist xs := by
  induction ps generalizing bs xs with
  | nil => cases bs <;> simp [fiberWords]
  | cons p ps ih =>
    cases bs with
    | nil => exact List.nil_sublist xs
    | cons b bs =>
      cases b with
      | false =>
        exact (ih bs (xs.filter (fun x => !(p x)))).trans List.filter_sublist
      | true =>
        exact (ih bs (xs.filter p)).trans List.filter_sublist

/-- Binary shortening: one actual fiber contains at least the input size
divided by the number of possible projections. Its cardinality occurs in
the original bin-count function `fibers`. Division-free form handles all
rounding, empty inputs, and repeated binary tests. -/
theorem exists_large_binary_fiber {α : Type} (ps : List (α → Bool))
    (xs : List α) :
    ∃ bs : List Bool, bs.length = ps.length ∧
      (fiberWords ps bs xs).length ∈ fibers ps xs ∧
      xs.length ≤ 2 ^ ps.length * (fiberWords ps bs xs).length := by
  induction ps generalizing xs with
  | nil =>
    exact ⟨[], rfl, by simp [fiberWords, fibers], by simp [fiberWords]⟩
  | cons p ps ih =>
    let ys := xs.filter p
    let zs := xs.filter (fun x => !(p x))
    have hsum : ys.length + zs.length = xs.length :=
      complementary_filter_lengths p xs
    by_cases h : ys.length ≤ zs.length
    · obtain ⟨bs, hlen, hmem, hsize⟩ := ih zs
      refine ⟨false :: bs, by simp [hlen], ?_, ?_⟩
      · change (fiberWords ps bs zs).length ∈ fibers ps ys ++ fibers ps zs
        exact List.mem_append.mpr (Or.inr hmem)
      · change xs.length ≤ 2 ^ (ps.length + 1) * (fiberWords ps bs zs).length
        exact double_fiber_step xs.length ps.length zs.length _ (by omega) hsize
    · obtain ⟨bs, hlen, hmem, hsize⟩ := ih ys
      refine ⟨true :: bs, by simp [hlen], ?_, ?_⟩
      · change (fiberWords ps bs ys).length ∈ fibers ps ys ++ fibers ps zs
        exact List.mem_append.mpr (Or.inl hmem)
      · change xs.length ≤ 2 ^ (ps.length + 1) * (fiberWords ps bs ys).length
        exact double_fiber_step xs.length ps.length ys.length _ (by omega) hsize

end GVCollision

/-! Integer comparisons used in the 64-symbol TVZ argument. The analytic
entropy bound and the combinatorial length estimates are given in the note. -/
namespace GV64

def lengthFloor : Nat → Nat
  | 3 => 8
  | 4 => 10
  | 5 => 11
  | 6 => 13
  | 7 => 15
  | 8 => 16
  | _ => 0

/-- Clearing denominators in 36/(7*m) < 3/d - 63/(20*d^2)
    produces 720*d^2 + 441*m < 420*m*d. -/
theorem shortMargins :
    ∀ d : Fin 9, 3 ≤ d.val →
      720*d.val^2 + 441*lengthFloor d.val < 420*lengthFloor d.val*d.val := by
  decide

/-- The rational slack after applying the average-distance bound at d ≥ 9. -/
theorem tailMargin (d : Nat) (h : 9 ≤ d) : 3087 < 380*d := by
  omega

end GV64

#print axioms BinaryGilbert.gilbertBound
#print axioms GVCollision.projection_collision
#print axioms GVCollision.weighted_projection_collision
#print axioms GV64.shortMargins
#print axioms GV64.tailMargin
#print axioms GVCollision.mem_fiberWords
#print axioms GVCollision.exists_large_binary_fiber
#print axioms GVCollision.fiberWords_sublist

namespace GVEllipticExample

/-- Two binary coordinates represent a + bθ with θ² = θ + 1 over F₂. -/
abbrev F4 := Bool × Bool

def add (u v : F4) : F4 :=
  (Bool.xor u.1 v.1, Bool.xor u.2 v.2)

def mul (u v : F4) : F4 :=
  (Bool.xor (u.1 && v.1) (u.2 && v.2),
   Bool.xor (Bool.xor (u.1 && v.2) (u.2 && v.1)) (u.2 && v.2))

def symbols : List F4 :=
  [(false, false), (true, false), (false, true), (true, true)]

/-- Evaluate x ↦ a*x + b at both points above each x-coordinate.
Each evaluation contributes the two binary coordinates in the chosen basis. -/
def affineWord (a b : F4) : List Bool :=
  symbols.flatMap fun x =>
    let y := add (mul a x) b
    [y.1, y.2, y.1, y.2]

def code : List (List Bool) :=
  symbols.flatMap fun a => symbols.map fun b => affineWord a b

def weightCount (w : Nat) : Nat :=
  (code.filter (fun v => v.count true == w)).length

/-- Binary Hamming distance on the common-length words of the code. -/
def distance (u v : List Bool) : Nat :=
  (List.zipWith Bool.xor u v).count true

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem length_and_size :
    code.length = 16 ∧ code.Nodup ∧
      code.map List.length = List.replicate 16 16 := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
/-- The entry in position w counts words of binary Hamming weight w. -/
theorem binary_weight_spectrum :
    (List.range 17).map weightCount =
      [1, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 1] := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem pairwise_distance_at_least_eight :
    code.Pairwise (fun u v => 8 ≤ distance u v) := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
/-- The constant zero and constant one evaluations attain the lower bound. -/
theorem distance_eight_attained :
    let u := affineWord (false, false) (false, false)
    let v := affineWord (false, false) (true, false)
    u ∈ code ∧ v ∈ code ∧ u ≠ v ∧ distance u v = 8 := by decide

end GVEllipticExample

#print axioms GVEllipticExample.length_and_size
#print axioms GVEllipticExample.binary_weight_spectrum
#print axioms GVEllipticExample.pairwise_distance_at_least_eight
#print axioms GVEllipticExample.distance_eight_attained
