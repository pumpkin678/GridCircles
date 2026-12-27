import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# OEIS A384700 — distinct circles determined by a two-row grid
Source of the question: https://oeis.org/A384700
Lean 4.19.0, mathlib v4.19.0.

The columns are 0,...,n-1.  We count real circles using the center and
the squared radius.  The final statement uses only the geometric predicate
and Set.ncard.  All auxiliary finite sets are constructed below.
-/

open Finset
open scoped BigOperators
noncomputable section
namespace GridCircles
open Classical

/-- A circle is identified by its center and squared radius. The incidence
condition in 'Determined' forces the squared radius to be positive. -/
@[ext] structure Circle where
  x : ℝ
  y : ℝ
  r2 : ℝ

/-- The point (i,t) lies on c. -/
def On (c : Circle) (t : ℝ) (i : ℕ) : Prop :=
  ((i : ℝ) - c.x)^2 + (t - c.y)^2 = c.r2

/-- Two distinct grid points in row t, and a third point in row u.
We only use (t,u) = (0,1) or (1,0), so these triples are noncollinear. -/
def Triple (n : ℕ) (c : Circle) (t u : ℝ) : Prop :=
  ∃ i j k : ℕ, i < j ∧ j < n ∧ k < n ∧ On c t i ∧ On c t j ∧ On c u k

/-- Every noncollinear triple in the grid has one of these two shapes.
The counted objects are circles, not choices of a witnessing triple. -/
def Determined (n : ℕ) (c : Circle) : Prop :=
  Triple n c 0 1 ∨ Triple n c 1 0

def circleSet (n : ℕ) : Set Circle := {c | Determined n c}

def count (n : ℕ) : ℕ := (circleSet n).ncard

/-! ## 1. Horizontal sections of a circle -/

def axis (c : Circle) : ℝ := 2 * c.x

def cut (c : Circle) (t : ℝ) : ℝ := c.x^2 + (t - c.y)^2 - c.r2

def key (s i : ℕ) : ℝ := (i : ℝ) * ((s : ℝ) - i)

lemma on_iff {c : Circle} {s : ℕ} (hs : axis c = (s : ℝ)) (t : ℝ) (i : ℕ) :
    On c t i ↔ key s i = cut c t := by
  unfold On key cut
  rw [← hs]
  unfold axis
  constructor <;> intro h <;> linarith only [h]

lemma axis_of_two {c : Circle} {t : ℝ} {i j : ℕ} (ij : i < j)
    (hi : On c t i) (hj : On c t j) : axis c = ((i+j : ℕ) : ℝ) := by
  have hij : (i : ℝ) < j := by exact_mod_cast ij
  unfold On at hi hj
  have h : ((i : ℝ) - j) * (2*c.x - ((i : ℝ) + j)) = 0 := by
    linarith only [hi,hj]
  rw [Nat.cast_add]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hij.ne))

lemma Triple.positive {n : ℕ} {c : Circle} {t u : ℝ} (h : Triple n c t u) :
    0 < c.r2 := by
  obtain ⟨i,j,_,ij,_,_,hi,hj,_⟩ := h
  have hs := axis_of_two ij hi hj
  unfold axis at hs
  rw [Nat.cast_add] at hs
  have hij : (i : ℝ) < j := by exact_mod_cast ij
  have hn : (i : ℝ) - c.x ≠ 0 := by linarith
  unfold On at hi
  rw [← hi]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hn) (sq_nonneg _)

theorem radius_positive {n : ℕ} {c : Circle} (h : c ∈ circleSet n) : 0 < c.r2 := by
  rcases h with h | h <;> exact h.positive

lemma key_eq (s i j : ℕ) : key s i = key s j ↔ i = j ∨ i + j = s := by
  have fact : key s i - key s j =
      ((i : ℝ) - j) * ((s : ℝ) - ((i : ℝ) + j)) := by unfold key; ring
  rw [← sub_eq_zero, fact, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · left; exact_mod_cast h
    · right; exact_mod_cast h.symm
  · rintro (h | h)
    · left; rw [h]
    · right; rw [← h, Nat.cast_add]

/-! ## 2. Distinct section values on one row

A section value is double precisely when the row contains a distinct
reflected partner. The smaller endpoint of such a pair belongs to 'lefts'.
The equality key_eq also handles tangent sections and missing partners.
-/

def lefts (n s : ℕ) : Finset ℕ := Ico (s + 1 - n) ((s + 1) / 2)

def r (n s : ℕ) : ℕ := (lefts n s).card

lemma mem_lefts {n s i : ℕ} : i ∈ lefts n s ↔ 2*i < s ∧ s < n+i := by
  rw [lefts, mem_Ico]
  omega

lemma r_eval (n s : ℕ) : r n s = (s+1)/2 - (s+1-n) := by
  simp [r, lefts]

def doubles (n s : ℕ) : Finset ℝ := (lefts n s).image (key s)
def singles (n s : ℕ) : Finset ℝ := (range n).image (key s)

lemma doubles_sub (n s : ℕ) : doubles n s ⊆ singles n s := by
  apply image_mono
  intro i hi
  rw [mem_lefts] at hi
  rw [mem_range]
  omega

lemma card_doubles (n s : ℕ) : (doubles n s).card = r n s := by
  apply card_image_iff.mpr
  intro i hi j hj eq
  simp only [mem_coe, mem_lefts] at hi hj
  rw [key_eq] at eq
  omega

def rights (n s : ℕ) : Finset ℕ := (range n).filter (fun j => s < 2*j ∧ j ≤ s)

lemma mem_rights {n s j : ℕ} : j ∈ rights n s ↔ j < n ∧ s < 2*j ∧ j ≤ s := by
  simp [rights]

lemma card_rights (n s : ℕ) : (rights n s).card = r n s := by
  unfold r
  refine card_bij' (fun j _ => s-j) (fun i _ => s-i) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_rights] at hj
    rw [mem_lefts]
    simp only; omega
  · intro i hi
    rw [mem_lefts] at hi
    rw [mem_rights]
    simp only; omega
  · intro j hj
    rw [mem_rights] at hj
    simp only; omega
  · intro i hi
    rw [mem_lefts] at hi
    simp only; omega

lemma card_singles (n s : ℕ) : (singles n s).card + r n s = n := by
  have hs : rights n s ⊆ range n := filter_subset _ _
  have im : singles n s = ((range n) \ rights n s).image (key s) := by
    apply Subset.antisymm _ (image_mono (key s) sdiff_subset)
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    by_cases h : i ∈ rights n s
    · rw [mem_rights] at h
      apply mem_image.mpr
      refine ⟨s-i, ?_, (key_eq _ _ _).mpr (Or.inr (by omega))⟩
      rw [mem_sdiff, mem_range, mem_rights]
      omega
    · exact mem_image.mpr ⟨i,mem_sdiff.mpr ⟨hi,h⟩,rfl⟩
  have inj : Set.InjOn (key s) (↑(range n \ rights n s) : Set ℕ) := by
    intro i hi j hj eq
    simp only [mem_coe, mem_sdiff, mem_range, mem_rights] at hi hj
    rw [key_eq] at eq
    omega
  rw [im, card_image_iff.mpr inj, ← card_rights n s, card_sdiff_add_card_eq_card hs,
    card_range]

/-! ## 3. Turning triples into a finite set of circles -/

def sections (n s : ℕ) : Finset (ℝ × ℝ) :=
  (doubles n s ×ˢ singles n s) ∪ (singles n s ×ˢ doubles n s)

lemma card_sections (n s : ℕ) :
    (sections n s).card + 3*(r n s)^2 = 2*n*r n s := by
  have sub := doubles_sub n s
  have H := card_union_add_card_inter (doubles n s ×ˢ singles n s)
    (singles n s ×ˢ doubles n s)
  rw [product_inter_product, inter_eq_left.mpr sub, inter_eq_right.mpr sub,
    card_product, card_product, card_product, card_doubles] at H
  unfold sections
  have h := congrArg (fun m => 2*m*r n s) (card_singles n s)
  dsimp at h
  linarith only [H,h]

lemma triple_to_data {n : ℕ} {c : Circle} {t u : ℝ} (h : Triple n c t u) :
    ∃ s ∈ range (2*n), axis c = (s : ℝ) ∧
      cut c t ∈ doubles n s ∧ cut c u ∈ singles n s := by
  obtain ⟨i,j,k,ij,jn,kn,hi,hj,hk⟩ := h
  have hs := axis_of_two ij hi hj
  refine ⟨i+j, mem_range.mpr (by omega), hs, ?_, ?_⟩
  · exact mem_image.mpr ⟨i,mem_lefts.mpr (by omega),(on_iff hs t i).mp hi⟩
  · exact mem_image.mpr ⟨k,mem_range.mpr kn,(on_iff hs u k).mp hk⟩

lemma data_to_triple {n s : ℕ} {c : Circle} {t u : ℝ} (hs : axis c = (s : ℝ))
    (hd : cut c t ∈ doubles n s) (ha : cut c u ∈ singles n s) :
    Triple n c t u := by
  obtain ⟨i,hi,hv⟩ := mem_image.mp hd
  obtain ⟨k,hk,hw⟩ := mem_image.mp ha
  rw [mem_lefts] at hi
  refine ⟨i,s-i,k,by omega,by omega,mem_range.mp hk,
    (on_iff hs t i).mpr hv,?_,(on_iff hs u k).mpr hw⟩
  exact (on_iff hs t (s-i)).mpr (((key_eq s (s-i) i).mpr (Or.inr (by omega))).trans hv)

def cuts (c : Circle) := (cut c 0, cut c 1)

lemma determined_iff (n : ℕ) (c : Circle) :
    Determined n c ↔ ∃ s ∈ range (2*n), axis c = (s : ℝ) ∧ cuts c ∈ sections n s := by
  simp only [sections, mem_union, mem_product, cuts]
  constructor
  · rintro (h | h)
    · obtain ⟨s,hr,hs,hd,ha⟩ := triple_to_data h
      exact ⟨s,hr,hs,Or.inl ⟨hd,ha⟩⟩
    · obtain ⟨s,hr,hs,hd,ha⟩ := triple_to_data h
      exact ⟨s,hr,hs,Or.inr ⟨ha,hd⟩⟩
  · rintro ⟨s,_,hs,⟨hd,ha⟩ | ⟨ha,hd⟩⟩
    · exact Or.inl (data_to_triple hs hd ha)
    · exact Or.inr (data_to_triple hs hd ha)

/-- The row constants at heights 0 and 1 and twice the center abscissa
recover the circle by solving two linear equations and one substitution. -/
abbrev Code := Σ _ : ℕ, ℝ × ℝ

def decode (a : Code) : Circle :=
  let x := (a.1 : ℝ)/2
  let y := (1 + a.2.1 - a.2.2)/2
  ⟨x,y,x^2 + y^2 - a.2.1⟩

lemma axis_decode (a : Code) : axis (decode a) = (a.1 : ℝ) := by
  unfold axis decode
  dsimp
  ring

lemma cuts_decode (a : Code) : cuts (decode a) = a.2 := by
  apply Prod.ext <;> simp only [cuts,cut,decode] <;> ring

lemma decode_cuts {c : Circle} {s : ℕ} (hs : axis c = (s : ℝ)) :
    decode ⟨s, cuts c⟩ = c := by
  apply Circle.ext <;> simp only [decode, cuts, cut, ← hs, axis] <;> ring

lemma decode_injective : Function.Injective decode := by
  intro a b h
  have he := congrArg axis h
  rw [axis_decode, axis_decode] at he
  have h1 : a.1 = b.1 := by exact_mod_cast he
  have h2 := congrArg cuts h
  rw [cuts_decode, cuts_decode] at h2
  exact Sigma.ext h1 (heq_of_eq h2)


/-- Every admissible triple really determines exactly one circle, in either
orientation of the two rows. This is independent of the counting argument. -/
theorem unique_circle {i j : ℕ} (ij : i < j) (k : ℕ) {t u : ℝ}
    (rows : (t = 0 ∧ u = 1) ∨ (t = 1 ∧ u = 0)) :
    ∃! c : Circle, On c t i ∧ On c t j ∧ On c u k := by
  let s := i + j
  obtain ⟨p,hp⟩ : ∃ p : ℝ × ℝ, ∀ c : Circle,
      cuts c = p ↔ cut c t = key s i ∧ cut c u = key s k := by
    rcases rows with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · refine ⟨(key s i,key s k),?_⟩
      intro c
      simp only [cuts, Prod.mk.injEq]
    · refine ⟨(key s k,key s i),?_⟩
      intro c
      simp only [cuts, Prod.mk.injEq, and_comm]
  let a : Code := ⟨s,p⟩
  refine ⟨decode a,?_,?_⟩
  · have hs : axis (decode a) = (s : ℝ) := axis_decode a
    have h := (hp (decode a)).mp (cuts_decode a)
    simp only [on_iff hs]
    exact ⟨h.1.symm, ((key_eq s j i).mpr (Or.inr (Nat.add_comm j i))).trans h.1.symm,
      h.2.symm⟩
  · rintro c ⟨hi,hj,hk⟩
    have hs : axis c = (s : ℝ) := axis_of_two ij hi hj
    have hc := (hp c).mpr ⟨((on_iff hs t i).mp hi).symm, ((on_iff hs u k).mp hk).symm⟩
    have h := decode_cuts hs
    rw [hc] at h
    exact h.symm

def allCodes (n : ℕ) : Finset Code :=
  (range (2*n)).sigma (sections n)

lemma circles_eq (n : ℕ) :
    circleSet n = (↑((allCodes n).image decode) : Set Circle) := by
  ext c
  change Determined n c ↔ c ∈ (allCodes n).image decode
  rw [determined_iff, mem_image]
  constructor
  · rintro ⟨s,hr,hs,hp⟩
    exact ⟨⟨s,cuts c⟩, mem_sigma.mpr ⟨hr,hp⟩, decode_cuts hs⟩
  · rintro ⟨a,ha,rfl⟩
    have h := mem_sigma.mp ha
    exact ⟨a.1,h.1,axis_decode a,by rw [cuts_decode]; exact h.2⟩

theorem circles_finite (n : ℕ) : (circleSet n).Finite := by
  rw [circles_eq]
  exact finite_toSet _

lemma count_sections (n : ℕ) : count n = ∑ s ∈ range (2*n), (sections n s).card := by
  rw [count, circles_eq, Set.ncard_coe_Finset, card_image_of_injective _ decode_injective,
    allCodes, card_sigma]

/-! ## 4. The two sums of multiplicities

Splitting at n and reversing the upper half gives a single sum with
increment f((i+1)/2) + f(i/2). Both divisions in this section are
Euclidean divisions of natural numbers. -/

lemma split_sum (n : ℕ) (f : ℕ → ℕ) :
    (∑ s ∈ range (2*n), f (r n s)) =
    ∑ i ∈ range n, (f ((i+1)/2) + f (i/2)) := by
  rw [two_mul, sum_range_add, sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [r_eval, Nat.sub_eq_zero_of_le (show i+1 ≤ n by omega), Nat.sub_zero]
  · rw [← sum_range_reflect (fun i => f (i/2)) n]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [r_eval]
    congr 1
    omega

lemma first_moment (n : ℕ) :
    2*(∑ s ∈ range (2*n), r n s) + n = n^2 := by
  rw [split_sum n (fun k => k)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h : (n+1)/2 + n/2 = n := by omega
    rw [h]
    linarith only [ih]

lemma step_square (n : ℕ) :
    12*(((n+1)/2)^2 + (n/2)^2) + 3*((n+1)%2) = 6*n^2 + 3 + 3*(n%2) := by
  rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with h | h
  · have h1 : (n+1)/2 = n/2 := by omega
    have h2 : (n+1)%2 = 1 := by omega
    have h3 : n%2 = 0 := by omega
    rw [h1,h2,h3]
    rw [congrArg (fun m : ℕ => m^2) h]
    ring
  · have h1 : (n+1)/2 = n/2+1 := by omega
    have h2 : (n+1)%2 = 0 := by omega
    have h3 : n%2 = 1 := by omega
    rw [h1,h2,h3]
    rw [congrArg (fun m : ℕ => m^2) h]
    ring

lemma second_moment (n : ℕ) :
    12*(∑ s ∈ range (2*n), (r n s)^2) + 3*n^2 + 3*(n%2) = 2*n^3 + 4*n := by
  rw [split_sum n (fun k => k^2)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    linarith only [ih, step_square n]

lemma count_and_squares (n : ℕ) :
    count n + 3*(∑ s ∈ range (2*n), (r n s)^2) + n^2 = n^3 := by
  have hs := sum_congr (s₁ := range (2*n)) rfl
    (fun s _ => card_sections n s)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← count_sections] at hs
  have h := congrArg (fun k => n*k) (first_moment n)
  dsimp at h
  linarith only [hs,h]

/-- The OEIS A384700 formula. Multiplication by four clears denominators
without rounded division or subtraction truncated at zero. -/
theorem a384700 (n : ℕ) :
    4 * count n + n^2 + 4*n = 2*n^3 + 3*(n%2) := by
  linarith only [count_and_squares n, second_moment n]

theorem a384700_even (n : ℕ) (h : n % 2 = 0) :
    (count n : ℝ) = (n:ℝ)^3/2 - (n:ℝ)^2/4 - n := by
  have H := a384700 n
  rw [h, mul_zero, add_zero] at H
  have H' : 4 * (count n : ℝ) + (n:ℝ)^2 + 4*n = 2*(n:ℝ)^3 := by exact_mod_cast H
  linarith only [H']

theorem a384700_odd (n : ℕ) (h : n % 2 = 1) :
    (count n : ℝ) = (n:ℝ)^3/2 - (n:ℝ)^2/4 - n + 3/4 := by
  have H := a384700 n
  rw [h, mul_one] at H
  have H' : 4 * (count n : ℝ) + (n:ℝ)^2 + 4*n = 2*(n:ℝ)^3 + 3 := by exact_mod_cast H
  linarith only [H']


/-! ## 5. A second, incidence-only formulation

Independently of the description by triples, count all positive-radius
circles containing at least three grid points. We prove that this definition
picks out the very same set of circles. -/

/-- Grid columns meeting c at height t. -/
def rowHits (n : ℕ) (c : Circle) (t : ℝ) : Finset ℕ :=
  (range n).filter (On c t)

lemma mem_rowHits {n i : ℕ} {c : Circle} {t : ℝ} :
    i ∈ rowHits n c t ↔ i < n ∧ On c t i := by simp [rowHits]

lemma axis_of_ne {c : Circle} {t : ℝ} {i j : ℕ} (ij : i ≠ j)
    (hi : On c t i) (hj : On c t j) : axis c = ((i+j : ℕ) : ℝ) := by
  rcases lt_or_gt_of_ne ij with h | h
  · exact axis_of_two h hi hj
  · rw [Nat.add_comm]
    exact axis_of_two h hj hi

lemma row_bound (n : ℕ) (c : Circle) (t : ℝ) :
    (rowHits n c t).card ≤ 2 := by
  by_contra! h
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp h
  rw [mem_rowHits] at hi hj hk
  have h1 := axis_of_ne ij hi.2 hj.2
  have h2 := axis_of_ne ik hi.2 hk.2
  have e : i+j = i+k := Nat.cast_injective (h1.symm.trans h2)
  omega

lemma triple_iff_hits (n : ℕ) (c : Circle) (t u : ℝ) :
    Triple n c t u ↔ 1 < (rowHits n c t).card ∧ 0 < (rowHits n c u).card := by
  rw [one_lt_card, card_pos]
  constructor
  · rintro ⟨i,j,k,ij,jn,kn,hi,hj,hk⟩
    exact ⟨⟨i,mem_rowHits.mpr ⟨ij.trans jn,hi⟩,j,mem_rowHits.mpr ⟨jn,hj⟩,ij.ne⟩,
      k,mem_rowHits.mpr ⟨kn,hk⟩⟩
  · rintro ⟨⟨i,hi,j,hj,ij⟩,k,hk⟩
    rw [mem_rowHits] at hi hj hk
    rcases lt_or_gt_of_ne ij with h | h
    · exact ⟨i,j,k,h,hj.1,hk.1,hi.2,hj.2,hk.2⟩
    · exact ⟨j,i,k,h,hi.1,hk.1,hj.2,hi.2,hk.2⟩

/-- A direct definition without any axis, pair-sum, or triple witnesses. -/
def throughThree (n : ℕ) : Set Circle :=
  {c | 0 < c.r2 ∧ 3 ≤ (rowHits n c 0).card + (rowHits n c 1).card}

theorem throughThree_eq (n : ℕ) : throughThree n = circleSet n := by
  ext c
  change (0 < c.r2 ∧ 3 ≤ (rowHits n c 0).card + (rowHits n c 1).card) ↔ Determined n c
  have l := row_bound n c 0
  have u := row_bound n c 1
  constructor
  · intro h
    rw [Determined, triple_iff_hits, triple_iff_hits]
    omega
  · intro h
    refine ⟨radius_positive h,?_⟩
    rw [Determined, triple_iff_hits, triple_iff_hits] at h
    omega

/-- A direct geometric statement including finiteness. -/
theorem a384700_geometric (n : ℕ) :
    (throughThree n).Finite ∧
    4 * (throughThree n).ncard + n^2 + 4*n = 2*n^3 + 3*(n%2) := by
  rw [throughThree_eq]
  exact ⟨circles_finite n,a384700 n⟩

#print axioms unique_circle
#print axioms a384700
#print axioms a384700_even
#print axioms a384700_odd
#print axioms a384700_geometric
end GridCircles
