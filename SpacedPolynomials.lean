import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spacing, exponential height and simultaneous flat witnesses

Statement and definitions from the Left to Solve formalization by @grokbotmath.
https://github.com/lefttosolve2/open-math-agents/blob/818fd5a81e0e2b4848b2125e621a6a5e545b21f3/statements/mo-466903.lean
Original question by Erschler, Frisch and Rychnovsky. Posted by H. A. Helfgott.
Upstream license Apache 2.0. Here the imports are narrowed and the placeholder is
replaced by the proof below, with additional theorems for the Laurent ring.
Technical work by ChatGPT/Codex. Project direction by Willy Nilsson.
-/
namespace OMA.S_mo_466903
open MvPolynomial
def IsGenCyclotomic {k : ℕ} (P : MvPolynomial (Fin k) ℤ) : Prop :=
  Irreducible P ∧ ∃ s t : Fin k →₀ ℕ, s ≠ t ∧ P ∣ monomial s (1 : ℤ) - monomial t 1

def SpacedPolynomialProperty {k : ℕ} (P : MvPolynomial (Fin k) ℤ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ Q : MvPolynomial (Fin k) ℤ, Q ≠ 0 →
    (∀ s, Q.coeff s = -1 ∨ Q.coeff s = 0 ∨ Q.coeff s = 1) → ¬ P ∣ expand N Q

end OMA.S_mo_466903

namespace Spacing
open MvPolynomial OMA.S_mo_466903
noncomputable section
abbrev E (k : ℕ) := Fin k →₀ ℕ
abbrev Poly (k : ℕ) := MvPolynomial (Fin k) ℤ
variable {k : ℕ}
abbrev atom (s : E k) : Poly k := monomial s 1

def Flat (Q : Poly k) : Prop :=
  ∀ s, Q.coeff s = -1 ∨ Q.coeff s = 0 ∨ Q.coeff s = 1

lemma flat_expand {Q : Poly k} (h : Flat Q) {n : ℕ} (hn : 0 < n) :
    Flat (expand n Q) := by
  intro s
  by_cases hs : (expand n Q).coeff s = 0
  · exact Or.inr (Or.inl hs)
  change (expand n Q).coeff s ≠ 0 at hs
  rw [← mem_support_iff, support_expand _ hn.ne', Finset.mem_image] at hs
  obtain ⟨t, -, rfl⟩ := hs
  rw [coeff_expand_smul _ hn.ne']
  exact h t

lemma no_atom {P : Poly k} (hp : Irreducible P) (h : ¬ IsGenCyclotomic P)
    (s : E k) : ¬ P ∣ atom s := by
  intro hd
  by_cases hs : s = 0
  · subst s
    apply hp.not_isUnit
    apply isUnit_of_dvd_one
    simpa [atom, monomial_zero'] using hd
  apply h
  refine ⟨hp,s,s+s,fun he => hs ?_,dvd_sub hd ?_⟩
  · exact add_left_cancel (show s+0=s+s by simpa using he) |>.symm
  · simpa only [atom, monomial_mul, one_mul] using dvd_mul_of_dvd_left hd (atom s)

theorem constant_case {P : Poly k} (hp : Irreducible P)
    (h : ∃ a : ℤ, P = C a) : SpacedPolynomialProperty P := by
  obtain ⟨a,rfl⟩ := h
  refine ⟨1,by decide,?_⟩
  intro Q hQ hf hd
  rw [expand_one_apply, C_dvd_iff_dvd_coeff] at hd
  obtain ⟨s,hs⟩ := support_nonempty.mpr hQ
  rw [mem_support_iff] at hs
  have ha : a ∣ 1 := by
    rcases hf s with h|h|h
    · simpa [h] using hd s
    · exact (hs h).elim
    · simpa [h] using hd s
  exact hp.not_isUnit ((isUnit_of_dvd_one ha).map C)

/-- Eliminate an arbitrary finite collection of distinct frequencies by first differences. -/
theorem extract {R I : Type*} [CommRing R] {p : R} (hp : Prime p)
    (x : I → R) (i : I) (S : Finset I)
    (hS : ∀ j ∈ S, ¬ p ∣ x i - x j) (b : R) (c : I → R)
    (hall : ∀ n : ℕ, p ∣ b * (x i)^n + ∑ j ∈ S, c j * (x j)^n) :
    p ∣ b := by
  classical
  induction S using Finset.induction_on generalizing b c with
  | empty => simpa using hall 0
  | @insert j S hj ih =>
    have H := hS j (Finset.mem_insert_self _ _)
    have h' : ∀ l ∈ S, ¬ p ∣ x i - x l := fun l hl => hS l (Finset.mem_insert_of_mem hl)
    have dh : p ∣ b * (x i - x j) := by
      apply ih h' _ (fun l => c l * (x l - x j))
      intro n
      have dn := dvd_sub (hall (n+1)) (dvd_mul_of_dvd_right (hall n) (x j))
      rw [Finset.sum_insert hj, Finset.sum_insert hj, mul_add, mul_add, Finset.mul_sum] at dn
      convert dn using 1
      have aux : ∀ l, c l * (x l - x j) * (x l)^n =
          c l * (x l)^(n+1) - x j * (c l * (x l)^n) := by intro l; ring
      simp only [aux, Finset.sum_sub_distrib]
      ring
    exact (hp.dvd_or_dvd dh).resolve_right H

lemma progression {P : Poly k} {M : ℕ}
    (hlarge : ∀ p : ℕ, p.Prime → M < p → P ∣ expand p P) (j : ℕ) :
    P ∣ expand (1+j*M.factorial) P := by
  have H : ∀ n : ℕ, n ∣ 1+j*M.factorial → P ∣ expand n P := by
    refine induction_on_primes ?_ ?_ ?_
    · simp
    · simp
    intro p a hp ih hd
    have hpa : p ∣ 1+j*M.factorial := dvd_trans (dvd_mul_right p a) hd
    have ha : a ∣ 1+j*M.factorial := dvd_trans (dvd_mul_left a p) hd
    have hpm : M < p := by
      by_contra! h
      have h1 := (Nat.dvd_add_left (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos h) j)).mp hpa
      exact hp.not_dvd_one h1
    rw [MvPolynomial.expand_mul]
    exact dvd_trans (hlarge p hp hpm) (map_dvd (expand p) (ih ha))
  exact H _ (dvd_refl _)

/-- Arithmetic end of the exterior-root test. -/
theorem no_stable_powers {P : Poly k} (hp : Irreducible P) (h : ¬ IsGenCyclotomic P)
    (hnc : ¬∃ a : ℤ, P = C a) (M : ℕ)
    (hlarge : ∀ p : ℕ, p.Prime → M < p → P ∣ expand p P) : False := by
  classical
  obtain ⟨s,hs⟩ := support_nonempty.mpr hp.ne_zero
  let L := M.factorial
  let x : E k → Poly k := fun i => atom (L • i)
  let c : E k → Poly k := fun i => monomial i (P.coeff i)
  have he : ∀ j ∈ P.support.erase s, ¬ P ∣ x s - x j := by
    intro j hj hd
    refine h ⟨hp,L • s,L • j,?_,hd⟩
    exact fun hm => (Finset.mem_erase.mp hj).1
      (((nsmul_right_inj (Nat.factorial_pos M).ne').mp hm).symm)
  have ds : P ∣ c s := by
    apply extract hp.prime x s _ he _ c
    intro n
    rw [Finset.add_sum_erase _ (fun i => c i * x i ^ n) hs]
    have hn := progression hlarge n
    conv_rhs at hn => rhs; rw [P.as_sum]
    rw [map_sum] at hn
    convert hn using 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [c, x, atom, monomial_pow, one_pow, monomial_mul, mul_one, expand_monomial,
      add_smul, one_smul, mul_smul, L]
  rw [show c s = C (P.coeff s) * atom s by simp only [atom,c,C_mul_monomial,mul_one]] at ds
  have dp := (hp.prime.dvd_or_dvd ds).resolve_right (no_atom hp h s)
  obtain ⟨a, -, hP⟩ := (dvd_C_iff_exists (mem_support_iff.mp hs)).mp dp
  exact hnc ⟨a,hP⟩

end
end Spacing

/- Finite separating directions and the effect of multiplication on the top face.
-/
namespace Spacing
open MvPolynomial
open scoped Pointwise
noncomputable section
variable {k : ℕ}

def wt (b : Fin k → ℕ) (s : E k) : ℕ := ∑ i, b i * s i
@[simp] theorem wt_add (b : Fin k → ℕ) (s t : E k) :
    wt b (s+t) = wt b s + wt b t := by
  simp [wt, mul_add, Finset.sum_add_distrib]

@[simp] theorem wt_smul (b : Fin k → ℕ) (n : ℕ) (s : E k) :
    wt b (n • s) = n * wt b s := by
  simp only [wt, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem digits (B : ℕ) (hB : 0 < B) (s t : Fin k → ℕ)
    (hs : ∀ i, s i < B) (ht : ∀ i, t i < B)
    (he : (∑ i, B^i.val * s i) = ∑ i, B^i.val * t i) : s=t := by
  induction k with
  | zero => exact funext fun i => Fin.elim0 i
  | succ k ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at he
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ',
      mul_assoc, ← Finset.mul_sum] at he
    have e0 := congrArg (· % B) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hs 0), Nat.mod_eq_of_lt (ht 0)] at e0
    rw [e0] at he
    have es := ih (fun i => s i.succ) (fun i => t i.succ)
      (fun i => hs _) (fun i => ht _) (Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel he))
    exact funext (Fin.cases e0 fun i => congrFun es i)

theorem direction (S : Finset (E k)) :
    ∃ b : Fin k → ℕ, Set.InjOn (wt b) ↑S := by
  let size : E k → ℕ := fun s => Finset.univ.sup fun i => s i
  let B := S.sup size + 1
  have H (s : E k) (hs : s ∈ S) (i : Fin k) : s i < B := by
    apply Nat.lt_add_one_of_le
    exact le_trans (Finset.le_sup (f := s) (Finset.mem_univ i)) (Finset.le_sup (f := size) hs)
  refine ⟨fun i => B^i.val, ?_⟩
  intro s hs t ht he
  exact Finsupp.ext (congrFun (digits B (Nat.succ_pos _) s t (H s hs) (H t ht) he))

def Top (P : Poly k) (b : Fin k → ℕ) (s : E k) : Prop :=
  s ∈ P.support ∧ ∀ t ∈ P.support, wt b t ≤ wt b s

lemma top_exists {P : Poly k} (hn : P ≠ 0) (b : Fin k → ℕ) : ∃ s, Top P b s :=
  P.support.exists_max_image (wt b) (support_nonempty.mpr hn)

lemma top_coeff {P G : Poly k} {b : Fin k → ℕ} {s t : E k}
    (hinj : Set.InjOn (wt b) ↑P.support) (hs : Top P b s) (ht : Top G b t) :
    (P * G).coeff (s+t) = P.coeff s * G.coeff t := by
  rw [coeff_mul, Finset.sum_eq_single (s,t)]
  · rintro ⟨u,v⟩ huv hne
    rw [Finset.mem_antidiagonal] at huv
    change u+v=s+t at huv
    by_cases h : u ∈ P.support
    · by_cases g : v ∈ G.support
      · have ep := congrArg (wt b) huv
        simp only [wt_add] at ep
        have hm := hs.2 u h
        have hn := ht.2 v g
        have hu : u=s := hinj h hs.1 (by omega)
        subst u
        have hv : v=t := add_left_cancel huv
        exact (hne (by rw [hv])).elim
      · simp [notMem_support_iff.mp g]
    · simp [notMem_support_iff.mp h]
  · simp

lemma top_product {P G : Poly k} {b : Fin k → ℕ} {s t : E k}
    (hinj : Set.InjOn (wt b) ↑P.support) (hs : Top P b s) (ht : Top G b t) :
    Top (P*G) b (s+t) := by
  constructor
  · rw [mem_support_iff,top_coeff hinj hs ht]
    exact mul_ne_zero (mem_support_iff.mp hs.1) (mem_support_iff.mp ht.1)
  · intro j hj
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp (support_mul P G hj)
    rw [wt_add, wt_add]
    exact add_le_add (hs.2 u hu) (ht.2 v hv)

lemma top_expand {Q : Poly k} {n : ℕ} (hn : 0 < n)
    {b : Fin k → ℕ} {u : E k} (hu : Top Q b u) : Top (expand n Q) b (n • u) := by
  unfold Top
  rw [support_expand _ hn.ne']
  refine ⟨Finset.mem_image_of_mem _ hu.1, ?_⟩
  intro j hj
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
  rw [wt_smul, wt_smul]
  exact Nat.mul_le_mul_left n (hu.2 v hv)

lemma top_eq {P : Poly k} {b : Fin k → ℕ} {s t : E k}
    (hs : Top P b s) (ht : Top P b t) : wt b s = wt b t :=
  le_antisymm (ht.2 s hs.1) (hs.2 t ht.1)

end
end Spacing

/- A cyclic determinant over the integer polynomial ring.
-/
namespace Spacing
open MvPolynomial
open scoped Matrix
noncomputable section
variable {k n : ℕ} [NeZero n]

def shift (n : ℕ) [NeZero n] (R : Type) [CommRing R] :
    Matrix (ZMod n) (ZMod n) R := Matrix.of fun i j => if j=i+1 then 1 else 0

lemma entry_shift (R : Type) [CommRing R] (i j : ZMod n) :
    shift n R i j = if j=i+1 then 1 else 0 := rfl

lemma shift_pow (R : Type) [CommRing R] (m : ℕ) (i j : ZMod n) :
    (shift n R ^ m) i j = if j=i+(m:ZMod n) then 1 else 0 := by
  induction m generalizing i j with
  | zero => simp [Matrix.one_apply, eq_comm]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [entry_shift, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [ih]
    simp [add_comm,add_left_comm]

theorem shift_order (R : Type) [CommRing R] :
    shift n R ^ n = 1 := by
  ext i j
  rw [shift_pow]
  simp [Matrix.one_apply,eq_comm]

def normMatrix (n : ℕ) [NeZero n] (b : Fin k → ℕ) (P : Poly k) :
    Matrix (ZMod n) (ZMod n) (Poly k) :=
  ∑ s ∈ P.support, monomial s (P.coeff s) • (shift n (Poly k) ^ wt b s)

def cyclicNorm (n : ℕ) [NeZero n] (b : Fin k → ℕ) (P : Poly k) : Poly k :=
  (normMatrix n b P).det

lemma map_normMatrix {R : Type} [CommRing R] (f : Poly k →+* R)
    (b : Fin k → ℕ) (P : Poly k) :
    f.mapMatrix (normMatrix n b P) =
    ∑ s ∈ P.support, f (monomial s (P.coeff s)) • (shift n R ^ wt b s) := by
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, normMatrix, Matrix.sum_apply,
      Matrix.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Matrix.smul_apply, smul_eq_mul, shift_pow, map_mul]
  split <;> simp

/-- All row sums equal the original polynomial. -/
lemma normMatrix_mulVec (b : Fin k → ℕ) (P : Poly k) :
    (normMatrix n b P) *ᵥ (fun _ => 1) = fun _ => P := by
  ext i : 1
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [mul_one, normMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, shift_pow]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one]
  exact support_sum_monomial_coeff P

theorem dvd_cyclicNorm (b : Fin k → ℕ) (P : Poly k) : P ∣ cyclicNorm n b P := by
  let A := normMatrix n b P
  let v : ZMod n → Poly k := fun _ => 1
  have hv : A *ᵥ v = P • v := by
    rw [show A *ᵥ v = (fun _ => P) from normMatrix_mulVec b P]
    ext i : 1
    simp [v]
  have h : A.det • v = P • (A.adjugate *ᵥ v) := by
    rw [← Matrix.mulVec_smul, ← hv, Matrix.mulVec_mulVec,
        Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨(A.adjugate *ᵥ v) 0, ?_⟩
  have h0 := congrFun h 0
  change A.det = _
  simpa only [Pi.smul_apply, smul_eq_mul, show v 0 = 1 from rfl, mul_one] using h0

private lemma shift_freshman {p : ℕ} [Fact p.Prime] {R I : Type} [CommRing R] [CharP R p]
    (S : Finset I) (c : I → R) (w : I → ℕ) :
    (∑ i ∈ S, c i • (shift p R ^ w i)) ^ p =
       ((∑ i ∈ S, c i)^p) • (1 : Matrix (ZMod p) (ZMod p) R) := by
  classical
  have hp := (Fact.out : p.Prime)
  induction S using Finset.induction_on with
  | empty => simp [zero_pow hp.ne_zero]
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
        add_pow_expChar_of_commute p, ih, add_pow_expChar (c j) _ p, add_smul]
    · rw [smul_pow, ← pow_mul, mul_comm (w j) p, pow_mul,
          shift_order, one_pow]
    · apply Commute.sum_right
      intro i _
      exact (((Commute.refl (shift p R)).pow_pow (w j) (w i)).smul_left _).smul_right _

/-- The determinant agrees coefficientwise modulo p with expanding the exponents by p. -/
theorem cyclic_congruence {p : ℕ} [Fact p.Prime] (b : Fin k → ℕ) (P : Poly k) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) (cyclicNorm p b P) =
    MvPolynomial.map (Int.castRingHom (ZMod p)) (expand p P) := by
  let f : Poly k →+* MvPolynomial (Fin k) (ZMod p) :=
    MvPolynomial.map (Int.castRingHom (ZMod p))
  have hF : frobenius (ZMod p) p = RingHom.id _ :=
    RingHom.ext fun x => ZMod.pow_card x
  have hex : expand p (f P) = (f P)^p := by
    have H := MvPolynomial.map_frobenius_expand (f := f P) p
    rwa [hF, MvPolynomial.map_id] at H
  rw [MvPolynomial.map_expand]
  change f (normMatrix p b P).det = expand p (f P)
  rw [hex, RingHom.map_det, map_normMatrix]
  apply frobenius_inj _ p
  rw [frobenius_def, frobenius_def, ← Matrix.det_pow,
      shift_freshman P.support (fun i => f (monomial i (P.coeff i))) (wt b)]
  rw [← map_sum, support_sum_monomial_coeff, Matrix.det_smul, Matrix.det_one,
      ZMod.card, mul_one]

lemma abs_coeff_expand (P : Poly k) {n : ℕ} (hn : 0 < n) (s : E k) :
    ((expand n P).coeff s).natAbs ≤ P.support.sup (fun u => (P.coeff u).natAbs) := by
  by_cases hs : s ∈ (expand n P).support
  · rw [support_expand _ hn.ne'] at hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    rw [coeff_expand_smul _ hn.ne']
    exact Finset.le_sup (f := fun u => (P.coeff u).natAbs) hi
  · rw [notMem_support_iff.mp hs]
    exact Nat.zero_le _

theorem norm_eq_expand {p : ℕ} [Fact p.Prime] {b : Fin k → ℕ} {P : Poly k}
    {B : ℕ} (hB : ∀ s, ((cyclicNorm p b P).coeff s).natAbs ≤ B)
    (hp : B + P.support.sup (fun u => (P.coeff u).natAbs) < p) :
    cyclicNorm p b P = expand p P := by
  apply MvPolynomial.ext
  intro s
  have hf := (Fact.out : p.Prime)
  have he := congrArg (fun Q => MvPolynomial.coeff s Q) (cyclic_congruence (p := p) b P)
  simp only [coeff_map, Int.coe_castRingHom] at he
  rw [← sub_eq_zero]
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := (p:ℤ))
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, he, sub_self]
  · have hh := Nat.add_le_add (hB s) (abs_coeff_expand P hf.pos s)
    exact lt_of_le_of_lt (Int.natAbs_sub_le _ _) (lt_of_le_of_lt hh hp)

theorem no_bounded_norms {P : Poly k} (hp : Irreducible P)
    (hn : ¬ OMA.S_mo_466903.IsGenCyclotomic P) (hnc : ¬∃ a : ℤ, P = C a)
    (b : Fin k → ℕ) (B : ℕ)
    (hB : ∀ (p : ℕ) [Fact p.Prime] (s : E k), ((cyclicNorm p b P).coeff s).natAbs ≤ B) :
    False := by
  apply no_stable_powers hp hn hnc (B + P.support.sup (fun u => (P.coeff u).natAbs))
  intro p hpr hlarge
  let : Fact p.Prime := ⟨hpr⟩
  rw [← norm_eq_expand (hB p) hlarge]
  exact dvd_cyclicNorm b P

end
end Spacing

/- The characteristic polynomial of the shift, and a determinant bound.
-/
namespace Spacing
open Polynomial
noncomputable section

variable {n : ℕ} [NeZero n]

private lemma shift_faithful (p : ℂ[X]) (hd : p.natDegree < n)
    (hz : aeval (shift n ℂ) p = 0) : p = 0 := by
  rw [aeval_eq_sum_range' hd] at hz
  ext j
  rw [coeff_zero]
  by_cases hj : j<n
  · have H := congrArg (fun M : Matrix (ZMod n) (ZMod n) ℂ => M 0 (j:ZMod n)) hz
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, shift_pow, zero_add,
      Matrix.zero_apply] at H
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)] at H
    · simpa using H
    · intro k hk hkj
      have hne : (j:ZMod n) ≠ (k:ZMod n) := by
        intro he
        have h := congrArg ZMod.val he
        rw [ZMod.val_natCast_of_lt hj, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)] at h
        exact hkj h.symm
      simp [hne]
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem shift_charpoly (n : ℕ) [NeZero n] : (shift n ℂ).charpoly = X^n - 1 := by
  let S := shift n ℂ
  let p := S.charpoly
  let q : ℂ[X] := X^n - 1
  have hn := NeZero.pos n
  have dp : p.natDegree = n := by simp [p, ZMod.card]
  have dq : q.natDegree = n := by
    simpa [q] using (natDegree_X_pow_sub_C (n:=n) (r:=(1:ℂ)))
  have hp : p.coeff n = 1 := dp ▸ S.charpoly_monic.coeff_natDegree
  have hqm : q.Monic := by simpa [q] using (monic_X_pow_sub_C (1:ℂ) hn.ne')
  have hq : q.coeff n = 1 := dq ▸ hqm.coeff_natDegree
  have H : (p-q).natDegree < n := by
    by_contra! h
    let j := (p-q).natDegree
    have hc : (p-q).coeff j = 0 := by
      rw [coeff_sub]
      rcases lt_or_eq_of_le h with hgt|he
      · rw [coeff_eq_zero_of_natDegree_lt (p:=p) (by unfold j; omega),
            coeff_eq_zero_of_natDegree_lt (p:=q) (by unfold j; omega), sub_zero]
      · rw [show j=n from he.symm, hp, hq, sub_self]
    have he : p-q=0 := leadingCoeff_eq_zero.mp hc
    rw [he, natDegree_zero] at h
    omega
  change p = q
  rw [← sub_eq_zero]
  apply shift_faithful _ H
  simp [p, S, q, Matrix.aeval_self_charpoly, shift_order]

lemma linear_bound (n : ℕ) [NeZero n] (a : ℂ) (ha : ‖a‖ ≤ 1) :
    ‖(aeval (shift n ℂ) (X - C a)).det‖ ≤ 2 := by
  rw [map_sub, aeval_X, aeval_C]
  have h : algebraMap ℂ (Matrix (ZMod n) (ZMod n) ℂ) a = Matrix.scalar _ a := by
    ext i j
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply]
  rw [h, ← neg_sub, Matrix.det_neg, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, ← Matrix.eval_charpoly, shift_charpoly, eval_sub, eval_pow,
      eval_X,eval_one]
  calc
    _ ≤ ‖a^n‖+‖(1:ℂ)‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [norm_pow, norm_one]; linarith [pow_le_one₀ (n:=n) (norm_nonneg a) ha]

theorem det_root_bound (n : ℕ) [NeZero n] (p : ℂ[X])
    (hl : ‖p.leadingCoeff‖ = 1) (hr : ∀ a, p.IsRoot a → ‖a‖ ≤ 1) :
    ‖(aeval (shift n ℂ) p).det‖ ≤ 2^p.natDegree := by
  have hpn : p ≠ 0 := by rintro rfl; simp at hl
  induction p using degree_lt_wf.induction with
  | h p ih =>
    by_cases hz : p.natDegree=0
    · have h0 : ‖p.coeff 0‖ = 1 := by rw [← hz, coeff_natDegree, hl]
      rw [hz, eq_C_of_natDegree_eq_zero hz, aeval_C, Algebra.algebraMap_eq_smul_one,
        Matrix.det_smul, Matrix.det_one, mul_one, norm_pow, h0, one_pow, pow_zero]
    have hpos : 0 < p.degree := by
      rw [degree_eq_natDegree hpn]
      exact_mod_cast Nat.pos_of_ne_zero hz
    obtain ⟨a,ha⟩ := Complex.exists_root hpos
    have h1 := hr a ha
    obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr ha
    have hgn : g ≠ 0 := by intro he; simp [he] at hg; contradiction
    have hd : p.natDegree = 1 + g.natDegree := by
      rw [hg, natDegree_mul (X_sub_C_ne_zero _) hgn, natDegree_X_sub_C]
    have hlt : g.degree < p.degree :=
      (natDegree_lt_natDegree_iff hgn).mp (by omega)
    have hgl : ‖g.leadingCoeff‖ = 1 := by
      rw [hg,leadingCoeff_mul,leadingCoeff_X_sub_C,one_mul] at hl
      exact hl
    have hgr : ∀ z, g.IsRoot z → ‖z‖ ≤ 1 := by
      intro z hzr
      apply hr
      rw [hg, IsRoot.def, eval_mul, hzr.eq_zero, mul_zero]
    have hb := ih g hlt hgl hgr hgn
    rw [hd, hg, map_mul, Matrix.det_mul, norm_mul, pow_add, pow_one]
    exact mul_le_mul (linear_bound n _ h1) hb (norm_nonneg _) (by norm_num)
end
end Spacing

/- Elementary finite Fourier sampling of a multivariate support on a cyclic group.
-/
namespace Spacing
open MvPolynomial
open scoped ComplexConjugate
noncomputable section
variable {k M : ℕ}

def Phase (z : Fin k → ℂ) : Prop := ∀ i, ‖z i‖ = 1

def tone (z : Fin k → ℂ) (s : E k) : ℂ := ∏ i, z i ^ s i

@[simp] lemma tone_unit {z : Fin k → ℂ} (hz : Phase z) (s : E k) :
    ‖tone z s‖ = 1 := by
  unfold Phase at hz
  simp [tone,norm_prod,norm_pow,hz]

lemma tone_mul (z u : Fin k → ℂ) (s : E k) :
    tone (fun i => z i * u i) s = tone z s * tone u s := by
  simp [tone,mul_pow,Finset.prod_mul_distrib]

lemma tone_smul (z : Fin k → ℂ) (s : E k) (n : ℕ) :
    tone z (n • s) = (tone z s)^n := by
  simp only [tone, Finsupp.smul_apply, smul_eq_mul, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm n (s i)]

def ev (z : Fin k → ℂ) : Poly k →+* ℂ := eval₂Hom (Int.castRingHom ℂ) z

theorem ev_def (z : Fin k → ℂ) (P : Poly k) :
    ev z P = ∑ s ∈ P.support, ((P.coeff s : ℤ) : ℂ) * tone z s := by
  rw [ev, coe_eval₂Hom,eval₂_eq']
  rfl

theorem ev_mono (z : Fin k → ℂ) (s : E k) (a : ℤ) :
    ev z (monomial s a) = (a:ℂ) * tone z s := by
  rw [ev, coe_eval₂Hom, eval₂_monomial]
  simp [Finsupp.prod_pow,tone]

def freq (M : ℕ) (b : Fin k → ℕ) (s : E k) : ZMod M := (wt b s : ZMod M)

theorem encoding (S : Finset (E k)) :
    ∃ (M : ℕ) (b : Fin k → ℕ), 0<M ∧ Set.InjOn (freq M b) ↑S := by
  obtain ⟨b,hb⟩ := direction S
  let M := S.sup (wt b)+1
  refine ⟨M,b,Nat.succ_pos _,?_⟩
  have H (s : E k) (hs : s ∈ S) : wt b s < M :=
    Nat.lt_add_one_of_le (Finset.le_sup (f:=wt b) hs)
  intro s hs t ht he
  unfold freq at he
  have h := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (H s hs),ZMod.val_natCast_of_lt (H t ht)] at h
  exact hb hs ht h

variable [NeZero M]
abbrev ch : AddChar (ZMod M) ℂ := ZMod.stdAddChar

@[simp] theorem ch_norm (j : ZMod M) : ‖ch j‖ = 1 := by
  rw [ch, ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

lemma ch_sum (u : ZMod M) :
    ∑ i, ch (u*i) = if u=0 then (M:ℂ) else 0 := by
  split_ifs with h
  · simp [h,AddChar.map_zero_eq_one,ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar M h)

lemma ch_orth (u v : ZMod M) :
    ∑ i, ch (u*i) * ch (-v*i) = if u=v then (M:ℂ) else 0 := by
  simp_rw [← AddChar.map_add_eq_mul, ← add_mul, ← sub_eq_add_neg]
  simp [ch_sum,sub_eq_zero]

lemma ch_over_sum {I : Type} (S : Finset I) (f : I → ZMod M) :
    ch (∑ i ∈ S, f i) = ∏ i ∈ S, ch (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, AddChar.map_add_eq_mul, ih]

def grid (b : Fin k → ℕ) (j : ZMod M) (i : Fin k) : ℂ := ch ((b i:ZMod M)*j)

lemma grid_phase (b : Fin k → ℕ) (j : ZMod M) : Phase (grid b j) := by
  intro i
  exact ch_norm _

lemma grid_formula (b : Fin k → ℕ) (j : ZMod M) (s : E k) :
    tone (grid b j) s = ch (freq M b s * j) := by
  unfold tone grid freq wt
  rw [Nat.cast_sum, Finset.sum_mul, ch_over_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_mul]
  ring_nf

lemma grid_extract (P : Poly k) (b : Fin k → ℕ)
    (hi : Set.InjOn (freq M b) ↑P.support) (s : E k) (hs : s ∈ P.support) :
    ∑ j : ZMod M, ev (grid b j) P * ch (-freq M b s * j) =
    ((P.coeff s : ℤ) : ℂ) * M := by
  simp_rw [ev_def, grid_formula, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ch_orth]
  rw [Finset.sum_eq_single_of_mem s hs]
  · simp
  intro t ht hts
  simp [show freq M b t ≠ freq M b s from fun h => hts (hi ht hs h)]

theorem coeff_le_of_torus (P : Poly k) (B : ℕ)
    (h : ∀ z, Phase z → ‖ev z P‖ ≤ (B:ℝ)) (s : E k) :
    (P.coeff s).natAbs ≤ B := by
  by_cases hs : s ∈ P.support
  · obtain ⟨M, b,hM,hi⟩ := encoding P.support
    let : NeZero M := ⟨hM.ne'⟩
    have H : ‖((P.coeff s : ℤ) : ℂ)*M‖ ≤ (B:ℝ)*M := by
      rw [← grid_extract P b hi s hs]
      refine le_trans (norm_sum_le _ _) ?_
      calc
        _ ≤ ∑ _j : ZMod M, (B:ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_mul, ch_norm, mul_one]
          exact h _ (grid_phase _ _)
        _ = _ := by simp [ZMod.card, mul_comm]
    rw [norm_mul,Complex.norm_natCast,Complex.norm_intCast] at H
    have H' := le_of_mul_le_mul_right H (by exact_mod_cast hM : (0:ℝ)<M)
    have hZ : |P.coeff s| ≤ (B:ℤ) := by exact_mod_cast H'
    rw [← Int.natCast_natAbs] at hZ
    exact_mod_cast hZ
  rw [notMem_support_iff.mp hs]
  exact Nat.zero_le _

end
end Spacing

/- From arithmetic obstructions to a genuinely exterior complex root.
-/
namespace Spacing
open Polynomial
noncomputable section
variable {k n : ℕ}

def fiber (P : Poly k) (b : Fin k → ℕ) (z : Fin k → ℂ) : ℂ[X] :=
  ∑ s ∈ P.support, C (((P.coeff s : ℤ) : ℂ) * tone z s) * X^wt b s

lemma fiber_eval (P : Poly k) (b : Fin k → ℕ) (z : Fin k → ℂ) (t : ℂ) :
    (fiber P b z).eval t =
    ∑ s ∈ P.support, ((P.coeff s : ℤ) : ℂ)*tone z s*t^(wt b s) := by
  simp [fiber, eval_finsetSum]

theorem fiber_at (P : Poly k) (b : Fin k → ℕ) (z : Fin k → ℂ) (t : ℂ) :
    (fiber P b z).eval t = ev (fun i => z i*t^(b i)) P := by
  rw [fiber_eval, ev_def]
  apply Finset.sum_congr rfl
  intro s _
  rw [tone_mul]
  simp only [tone, wt, ← pow_mul, Finset.prod_pow_eq_pow_sum, mul_assoc]

lemma fiber_product (P G : Poly k) (b : Fin k → ℕ) (z : Fin k → ℂ) (t : ℂ) :
    (fiber (P*G) b z).eval t = (fiber P b z).eval t * (fiber G b z).eval t := by
  simp only [fiber_at,map_mul]

lemma fiber_coeff {P : Poly k} {b : Fin k → ℕ} (z : Fin k → ℂ) {u : E k}
    (hi : Set.InjOn (wt b) ↑P.support) (hu : u ∈ P.support) :
    (fiber P b z).coeff (wt b u) = ((P.coeff u : ℤ) : ℂ)*tone z u := by
  rw [fiber, Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem u hu]
  · rw [coeff_C_mul_X_pow,if_pos rfl]
  intro s hs hne
  rw [coeff_C_mul_X_pow, if_neg fun h => hne (hi hs hu h.symm)]

lemma fiber_top {P : Poly k} {b : Fin k → ℕ} {u : E k} {z : Fin k → ℂ}
    (hi : Set.InjOn (wt b) ↑P.support) (hu : Top P b u) (hz : Phase z)
    (ht : IsUnit (P.coeff u)) :
    (fiber P b z).natDegree = wt b u ∧ ‖(fiber P b z).leadingCoeff‖ = 1 := by
  have hc : ‖(fiber P b z).coeff (wt b u)‖ = 1 := by
    rw [fiber_coeff z hi hu.1, norm_mul, tone_unit hz, mul_one]
    rcases Int.isUnit_iff.mp ht with h|h <;> simp [h]
  have hd : (fiber P b z).natDegree = wt b u := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_sum_le_of_forall_le
      intro s hs
      exact (natDegree_C_mul_X_pow_le _ _).trans (hu.2 s hs)
    · intro he
      simp [he] at hc
  exact ⟨hd,by rw [← coeff_natDegree,hd,hc]⟩

theorem fiber_norm [NeZero n] (P : Poly k) (b : Fin k → ℕ) (z : Fin k → ℂ) :
    ev z (cyclicNorm n b P) = (aeval (shift n ℂ) (fiber P b z)).det := by
  rw [cyclicNorm, RingHom.map_det, map_normMatrix, fiber, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [map_mul, map_pow, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, ev_mono]

/-- A root witness on a single fiber. No Mahler measure or analytic estimates are assumed. -/
theorem exterior {P : Poly k} (hp : Irreducible P)
    (hn : ¬ OMA.S_mo_466903.IsGenCyclotomic P) (hnc : ¬∃ a : ℤ, P = MvPolynomial.C a)
    {b : Fin k → ℕ} {u : E k} (hi : Set.InjOn (wt b) ↑P.support)
    (hu : Top P b u) (ht : IsUnit (P.coeff u)) :
    ∃ z, Phase z ∧ ∃ a : ℂ, (fiber P b z).IsRoot a ∧ 1 < ‖a‖ := by
  by_contra! h
  apply no_bounded_norms hp hn hnc b (2^(wt b u))
  intro p hpr
  apply coeff_le_of_torus
  intro z hz
  obtain ⟨hd,hl⟩ := fiber_top hi hu hz ht
  rw [fiber_norm]
  simpa only [hd, Nat.cast_pow, Nat.cast_ofNat] using det_root_bound p _ hl (h z hz)

end
end Spacing

/- A finite bilinear norm. We use entrywise multipliers with no choice of a matrix norm instance.
-/
namespace Spacing
noncomputable section

variable {J : Type} [Fintype J]

def Good (u : J → ℂ) : Prop := ∑ i, ‖u i‖^2 ≤ (Fintype.card J : ℝ)

def pair (A : J → J → ℂ) (u v : J → ℂ) : ℂ := ∑ i, ∑ j, u i * A i j * v j

def scores (A : J → J → ℂ) : Set ℝ :=
  {x | ∃ u v, Good u ∧ Good v ∧ x = ‖pair A u v‖}

def gauge (A : J → J → ℂ) : ℝ := sSup (scores A)

theorem good_zero : Good (fun _ : J => 0) := by simp [Good]

lemma good_point {u : J → ℂ} (h : Good u) (i : J) :
    ‖u i‖ ≤ (Fintype.card J:ℝ)+1 := by
  have H := le_trans (Finset.single_le_sum (f:=fun i => ‖u i‖^2)
      (fun j (_ : j ∈ Finset.univ) => sq_nonneg _) (Finset.mem_univ i)) h
  nlinarith [sq_nonneg (‖u i‖ - 1)]

lemma scores_nonempty (A : J → J → ℂ) : (scores A).Nonempty :=
  ⟨_,_,_,good_zero,good_zero,rfl⟩

lemma scores_bdd (A : J → J → ℂ) : BddAbove (scores A) := by
  let B : ℝ := Fintype.card J + 1
  refine ⟨∑ i, ∑ j, B * ‖A i j‖ * B, ?_⟩
  rintro _ ⟨u,v,hu,hv,rfl⟩
  unfold pair
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro i _
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul, norm_mul]
  have hi := good_point hu i
  have hj := good_point hv j
  unfold B
  exact mul_le_mul (mul_le_mul_of_nonneg_right hi (norm_nonneg _)) hj (norm_nonneg _)
      (by positivity)

lemma pair_le (A : J → J → ℂ) {u v : J → ℂ} (hu : Good u) (hv : Good v) :
    ‖pair A u v‖ ≤ gauge A := le_csSup (scores_bdd A) ⟨u,v,hu,hv,rfl⟩

lemma gauge_le {A : J → J → ℂ} {c : ℝ}
    (h : ∀ u v, Good u → Good v → ‖pair A u v‖ ≤ c) :
    gauge A ≤ c := by
  apply csSup_le (scores_nonempty A)
  rintro _ ⟨u,v,hu,hv,rfl⟩
  exact h u v hu hv

lemma gauge_nonneg (A : J → J → ℂ) : 0 ≤ gauge A :=
  le_trans (norm_nonneg _) (pair_le A good_zero good_zero)

lemma pair_const (A : J → J → ℂ) (c : ℂ) (u v : J → ℂ) :
    pair (fun i j => c * A i j) u v = c * pair A u v := by
  simp only [pair, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma pair_left (A : J → J → ℂ) (c : ℂ) (u v : J → ℂ) :
    pair A (fun i => c * u i) v = c * pair A u v := by
  simp only [pair, Finset.mul_sum,mul_assoc]

lemma pair_right (A : J → J → ℂ) (c : ℂ) (u v : J → ℂ) :
    pair A u (fun i => c * v i) = c * pair A u v := by
  simp only [pair, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma good_shrink {u : J → ℂ} (hu : Good u) {w : J → ℂ} (hw : ∀ i, ‖w i‖ ≤ 1) :
    Good (fun i => u i * w i) := by
  apply le_trans _ hu
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right (norm_nonneg _) (hw i)) 2

lemma pair_left_small (A : J → J → ℂ) {δ : ℝ} (hd : 0 < δ)
    {u v w : J → ℂ} (hu : Good u) (hv : Good v) (hw : ∀ i, ‖w i‖ ≤ δ) :
    ‖pair A (fun i => u i * w i) v‖ ≤ δ * gauge A := by
  have h : ∀ i, ‖w i / (δ:ℂ)‖ ≤ 1 := by
    intro i
    rw [norm_div, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    exact (div_le_one hd).mpr (hw i)
  have he : (fun i => u i * w i) = fun i => (δ:ℂ) * (u i * (w i / (δ:ℂ))) := by
    ext1 i
    have hn : (δ:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [mul_left_comm, mul_div_cancel₀ _ hn]
  rw [he,pair_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  exact mul_le_mul_of_nonneg_left (pair_le A (good_shrink hu h) hv) hd.le

lemma pair_right_small (A : J → J → ℂ) {δ : ℝ} (hd : 0 < δ)
    {u v w : J → ℂ} (hu : Good u) (hv : Good v) (hw : ∀ i, ‖w i‖ ≤ δ) :
    ‖pair A u (fun i => v i * w i)‖ ≤ δ * gauge A := by
  have h : ∀ i, ‖w i / (δ:ℂ)‖ ≤ 1 := by
    intro i
    rw [norm_div, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    exact (div_le_one hd).mpr (hw i)
  have he : (fun i => v i * w i) = fun i => (δ:ℂ) * (v i * (w i / (δ:ℂ))) := by
    ext1 i
    have hn : (δ:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [mul_left_comm, mul_div_cancel₀ _ hn]
  rw [he,pair_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  exact mul_le_mul_of_nonneg_left (pair_le A hu (good_shrink hv h)) hd.le

/-- Schur multiplication by a single phase on the left and another on the right. -/
lemma wave_error (A : J → J → ℂ) {δ : ℝ} (hd : 0 < δ)
    {u v a b : J → ℂ} (hu : Good u) (hv : Good v)
    (ha : ∀ i, ‖a i - 1‖ ≤ δ) (hb : ∀ i, ‖b i - 1‖ ≤ δ)
    (hb1 : ∀ i, ‖b i‖ ≤ 1) :
    ‖pair (fun i j => (a i*b j - 1)*A i j) u v‖ ≤ 2*δ*gauge A := by
  have he : pair (fun i j => (a i*b j - 1)*A i j) u v =
      pair A (fun i => u i * (a i - 1)) (fun j => v j * b j) +
      pair A u (fun j => v j * (b j - 1)) := by
    simp only [pair, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  refine le_trans (norm_add_le _ _) ?_
  have h1 := pair_left_small A hd hu (good_shrink hv hb1) ha
  have h2 := pair_right_small A hd hu hv hb
  linarith

end
end Spacing

/- An exact norm estimate for a finite collection of distinct frequencies.
-/
namespace Spacing
open scoped ComplexConjugate
noncomputable section
variable {M : ℕ} [NeZero M] {I : Type}

def trf (u : ZMod M → ℂ) (x : ZMod M) : ℂ := ∑ i, u i * ch (x*i)

lemma conj_ch (x : ZMod M) : conj (ch x) = ch (-x) := by
  rw [← Complex.inv_eq_conj (ch_norm x), AddChar.map_neg_eq_inv]

lemma kernel_sum (i j : ZMod M) :
    ∑ x, ch (x*i) * conj (ch (x*j)) = if i=j then (M:ℂ) else 0 := by
  rw [← ch_orth]
  apply Finset.sum_congr rfl
  intro x _
  rw [conj_ch, neg_mul, mul_comm x j, mul_comm x i]

lemma parseval (u : ZMod M → ℂ) :
    ∑ x, ‖trf u x‖^2 = (M:ℝ) * ∑ i, ‖u i‖^2 := by
  have H (x : ZMod M) :
      trf u x * conj (trf u x) =
        ∑ i, ∑ j, (u i * conj (u j)) * (ch (x*i) * conj (ch (x*j))) := by
    simp only [trf, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', H]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, kernel_sum]
  simp [mul_comm]

lemma trf_bound {u : ZMod M → ℂ} (hu : Good u)
    {r : I → ZMod M} {S : Finset I} (hr : Set.InjOn r ↑S) :
    ∑ s ∈ S, ‖trf u (r s)‖^2 ≤ (M:ℝ)^2 := by
  classical
  calc
    _ = ∑ x ∈ S.image r, ‖trf u x‖^2 := (Finset.sum_image hr).symm
    _ ≤ ∑ x, ‖trf u x‖^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    _ ≤ _ := by
      rw [parseval, pow_two]
      rw [Good, ZMod.card] at hu
      exact mul_le_mul_of_nonneg_left hu (by positivity)

def waves (S : Finset I) (r : I → ZMod M) (a : I → ℂ) (i j : ZMod M) : ℂ :=
  ∑ s ∈ S, a s * (ch (r s*i) * ch (-r s*j))

lemma waves_pair (S : Finset I) (r : I → ZMod M) (a : I → ℂ) (u v : ZMod M → ℂ) :
    pair (waves S r a) u v = ∑ s ∈ S, a s * (trf u (r s) * trf v (-r s)) := by
  unfold pair waves trf
  simp only [Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=S)]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma waves_upper {S : Finset I} {r : I → ZMod M} {a : I → ℂ}
    {B : ℝ} (hB : 0 ≤ B) (hr : Set.InjOn r ↑S) (ha : ∀ s ∈ S, ‖a s‖ ≤ B) :
    gauge (waves S r a) ≤ B*(M:ℝ)^2 := by
  apply gauge_le
  intro u v hu hv
  rw [waves_pair]
  apply le_trans (norm_sum_le _ _)
  have hnr : Set.InjOn (fun s => -r s) ↑S := by
    intro x hx y hy he
    exact hr hx hy (neg_injective he)
  have H : ∀ s ∈ S, ‖a s * (trf u (r s) * trf v (-r s))‖ ≤
      B*((‖trf u (r s)‖^2+‖trf v (-r s)‖^2)/2) := by
    intro s hs
    rw [norm_mul, norm_mul]
    apply mul_le_mul (ha s hs) _ (by positivity) hB
    nlinarith [sq_nonneg (‖trf u (r s)‖ - ‖trf v (-r s)‖)]
  apply le_trans (Finset.sum_le_sum H)
  rw [← Finset.mul_sum,← Finset.sum_div,Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ hB
  linarith [trf_bound hu hr,trf_bound hv hnr]

lemma test_good (r : ZMod M) : Good fun i => ch (r*i) := by
  simp [Good]

lemma test_trf (r t : ZMod M) :
    trf (fun i => ch (-r*i)) t = if t=r then (M:ℂ) else 0 := by
  unfold trf
  rw [← ch_orth]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma waves_lower {S : Finset I} {r : I → ZMod M} {a : I → ℂ}
    (hr : Set.InjOn r ↑S) {i : I} (hi : i ∈ S) :
    ‖a i‖*(M:ℝ)^2 ≤ gauge (waves S r a) := by
  have h := pair_le (waves S r a) (test_good (-r i)) (test_good (- -r i))
  rw [waves_pair, Finset.sum_eq_single_of_mem i hi] at h
  · rw [test_trf, test_trf, if_pos rfl, if_pos rfl, norm_mul, norm_mul, Complex.norm_natCast, ← pow_two] at h
    exact h
  intro j hj hji
  rw [test_trf, if_neg (fun e => hji (hr hj hi e)), zero_mul, mul_zero]

end
end Spacing

/- Reverse the chosen weight, then apply scalar maximum modulus to finite bilinear forms.
-/
namespace Spacing
open Polynomial
noncomputable section

variable {k : ℕ}

def revP (P : Poly k) (b : Fin k → ℕ) (D : ℕ) (z : Fin k → ℂ) : ℂ[X] :=
  ∑ s ∈ P.support, C (((P.coeff s : ℤ):ℂ)*tone z s)*X^(D-wt b s)

lemma rev_eval (P : Poly k) (b : Fin k → ℕ) (D : ℕ) (z : Fin k → ℂ) (t : ℂ) :
    (revP P b D z).eval t =
    ∑ s ∈ P.support, ((P.coeff s : ℤ):ℂ)*tone z s*t^(D-wt b s) := by
  simp [revP,eval_finsetSum]

lemma rev_zero {P : Poly k} {b : Fin k → ℕ} {u : E k} {z : Fin k → ℂ}
    (hi : Set.InjOn (wt b) ↑P.support) (hu : Top P b u) (hz : Phase z) :
    revP P b (wt b u) z ≠ 0 := by
  intro h
  have he : (revP P b (wt b u) z).eval 0 = 0 := by simp [h]
  rw [rev_eval,Finset.sum_eq_single_of_mem u hu.1] at he
  · have hc : ((P.coeff u : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (MvPolynomial.mem_support_iff.mp hu.1)
    have ht : tone z u ≠ 0 := norm_ne_zero_iff.mp (by rw [tone_unit hz]; norm_num)
    simp [hc,ht] at he
  intro s hs hne
  have hlt : wt b s < wt b u :=
    lt_of_le_of_ne (hu.2 s hs) fun h => hne (hi hs hu.1 h)
  rw [zero_pow (Nat.sub_pos_of_lt hlt).ne',mul_zero]

lemma rev_eq {P : Poly k} {b : Fin k → ℕ} {u : E k}
    (hu : Top P b u) (z : Fin k → ℂ) {t : ℂ} (ht : t ≠ 0) :
    (revP P b (wt b u) z).eval t = t^wt b u * (fiber P b z).eval t⁻¹ := by
  rw [rev_eval,fiber_eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [pow_sub₀ t ht (hu.2 s hs),inv_pow]
  ring

lemma rev_prod {P G : Poly k} {b : Fin k → ℕ} {u v : E k}
    (hi : Set.InjOn (wt b) ↑P.support) (hu : Top P b u) (hv : Top G b v)
    (z : Fin k → ℂ) {t : ℂ} (ht : t ≠ 0) :
    (revP (P*G) b (wt b (u+v)) z).eval t =
    (revP P b (wt b u) z).eval t * (revP G b (wt b v) z).eval t := by
  rw [rev_eq (top_product hi hu hv) _ ht,rev_eq hu _ ht,rev_eq hv _ ht,
      fiber_product,wt_add,pow_add]
  ring

lemma exterior_disc {P : Poly k} {b : Fin k → ℕ} {u : E k} {z : Fin k → ℂ}
    (hi : Set.InjOn (wt b) ↑P.support) (hu : Top P b u) (hz : Phase z)
    {a : ℂ} (ha : (fiber P b z).IsRoot a) (hlt : 1 < ‖a‖) :
    ∃ (t : ℂ) (r m : ℝ), t ≠ 0 ∧ ‖t‖ < r ∧ r < 1 ∧ 0 < m ∧
      (revP P b (wt b u) z).eval t = 0 ∧
      ∀ w : ℂ, ‖w‖ = r → m ≤ ‖(revP P b (wt b u) z).eval w‖ := by
  classical
  let f := revP P b (wt b u) z
  have hf : f ≠ 0 := rev_zero hi hu hz
  have hn : a ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have han : ‖a⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hlt
  obtain ⟨r,hr,hr'⟩ := (Set.Ioo_infinite han).exists_notMem_finset
    (f.roots.toFinset.image fun y => ‖y‖)
  have hpos : 0 < r := lt_of_le_of_lt (norm_nonneg _) hr.1
  have hne : (Metric.sphere (0:ℂ) r).Nonempty :=
    ⟨(r:ℂ), by simp [abs_of_pos hpos]⟩
  obtain ⟨w, hw, hw'⟩ := (isCompact_sphere (0:ℂ) r).exists_isMinOn hne
    (f.continuous.norm.continuousOn)
  refine ⟨a⁻¹,r,‖f.eval w‖,inv_ne_zero hn,hr.1,hr.2,?_,?_,?_⟩
  · apply norm_pos_iff.mpr
    intro he
    apply hr'
    refine Finset.mem_image.mpr ⟨w,?_,?_⟩
    · exact Multiset.mem_toFinset.mpr ((mem_roots hf).mpr he)
    · simpa [Metric.mem_sphere] using hw
  · rw [rev_eq hu _ (inv_ne_zero hn),inv_inv,ha.eq_zero,mul_zero]
  · intro y hy
    exact hw' (show y ∈ Metric.sphere (0:ℂ) r by simpa [Metric.mem_sphere] using hy)

variable {J : Type} [Fintype J]

/-- Maximum modulus applied after pairing, so the estimate does not depend on J. -/
theorem disc_majorant (G : J → J → ℂ[X]) {r c : ℝ} {t : ℂ} (ht : ‖t‖ < r)
    (h : ∀ w : ℂ, ‖w‖=r → gauge (fun i j => (G i j).eval w) ≤ c) :
    gauge (fun i j => (G i j).eval t) ≤ c := by
  apply gauge_le
  intro u v hu hv
  let p := ∑ i, ∑ j, C (u i) * G i j * C (v j)
  have he (w : ℂ) : pair (fun i j => (G i j).eval w) u v = p.eval w := by
    simp [p,pair,eval_finsetSum]
  rw [he]
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) ht
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (f:=fun a => p.eval a)
    (Metric.isBounded_ball (x:=(0:ℂ)) (r:=r)) (p.differentiable.diffContOnCl)
  · intro w hw
    rw [frontier_ball _ hr.ne', Metric.mem_sphere,dist_zero_right] at hw
    rw [← he]
    exact (pair_le _ hu hv).trans (h w hw)
  · exact subset_closure (by simpa [Metric.mem_ball] using ht)

end
end Spacing

/- A choice of roots uniform on a given finite family of characters.
-/
namespace Spacing
open Filter Topology
noncomputable section
variable {k : ℕ}

lemma small_roots {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℕ, 0 < B ∧ ∀ N : ℕ, B ≤ N → ∀ z : ℂ, ‖z‖=1 →
    ∃ u : ℂ, ‖u‖=1 ∧ u^N=z ∧ ‖u-1‖ < ε := by
  let d := min 1 (ε/2)
  have hd : 0 < d := lt_min one_pos (by linarith)
  obtain ⟨B,hB⟩ := exists_nat_gt (Real.pi/d)
  have hb : (0:ℝ) < B := lt_trans (div_pos Real.pi_pos hd) hB
  refine ⟨B, by exact_mod_cast hb, ?_⟩
  intro N hN z hz
  have hn : (0:ℝ) < N := lt_of_lt_of_le hb (by exact_mod_cast hN)
  have hn' : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let a := (z.arg / N : ℝ)
  have ha : ‖(a:ℂ) * Complex.I‖ < d := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
    rw [show a=z.arg/N from rfl,abs_div,abs_of_pos hn,div_lt_iff₀ hn]
    exact lt_of_le_of_lt (Complex.abs_arg_le_pi z) (by
      rw [mul_comm,← div_lt_iff₀ hd]
      exact hB.trans_le (by exact_mod_cast hN))
  refine ⟨Complex.exp (a*Complex.I),Complex.norm_exp_ofReal_mul_I _,?_,?_⟩
  · rw [← Complex.exp_nat_mul,← mul_assoc,show (N:ℂ)*(a:ℂ)=(z.arg:ℂ) by
           simp only [a,Complex.ofReal_div, Complex.ofReal_natCast]
           exact mul_div_cancel₀ _ hn']
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  · exact (Complex.norm_exp_sub_one_le (ha.le.trans (min_le_left _ _))).trans_lt (by
      linarith [ha.trans_le (min_le_right 1 (ε/2))])

lemma roots_near (S : Finset (E k)) {δ : ℝ} (hd : 0 < δ) :
    ∃ B : ℕ, 0 < B ∧ ∀ N : ℕ, B ≤ N → ∀ z : Fin k → ℂ, Phase z →
    ∃ u : Fin k → ℂ, Phase u ∧ (∀ i, u i ^ N=z i) ∧ ∀ s ∈ S, ‖tone u s - 1‖ ≤ δ := by
  have ht : ∀ᶠ u in 𝓝 (1 : Fin k → ℂ), ∀ s ∈ (S : Set (E k)), ‖tone u s - 1‖ ≤ δ := by
    rw [eventually_all_finite S.finite_toSet]
    intro s _
    have hc : Continuous (fun u : Fin k → ℂ => ‖tone u s - 1‖) := by
      unfold tone
      fun_prop
    apply (hc.continuousAt.eventually (gt_mem_nhds (show ‖tone (1 : Fin k → ℂ) s - 1‖ < δ
      by simpa [tone] using hd))).mono
    exact fun _ h => le_of_lt h
  obtain ⟨ε,he,hball⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨B,hB,h⟩ := small_roots he
  refine ⟨B,hB,?_⟩
  intro N hN z hz
  choose u hu hu' hu'' using fun i => h N hN (z i) (hz i)
  refine ⟨u,hu,hu',hball ?_⟩
  rw [Metric.mem_ball,dist_pi_lt_iff he]
  exact fun i => by simpa [dist_eq_norm] using hu'' i

end
end Spacing

/- Recover coefficient sizes as the norm of a sampled matrix.
-/
namespace Spacing
open MvPolynomial
open scoped ComplexConjugate
noncomputable section
variable {k N M : ℕ} {J : Type}

def patch (z : Fin k → ℂ) (U : J → Fin k → ℂ) (i j : J) : Fin k → ℂ :=
  fun l => z l * (U i l * conj (U j l))

lemma tone_patch (z : Fin k → ℂ) (U : J → Fin k → ℂ) (i j : J) (s : E k) :
    tone (patch z U i j) s = tone z s * (tone (U i) s * conj (tone (U j) s)) := by
  unfold patch
  rw [tone_mul,tone_mul]
  simp [tone,map_prod]

def sample (P : Poly k) (b : Fin k → ℕ) (D : ℕ) (z : Fin k → ℂ)
    (U : J → Fin k → ℂ) (t : ℂ) (i j : J) : ℂ :=
  (revP P b D (patch z U i j)).eval t

def size (Q : Poly k) (s : E k) : ℝ := ‖((Q.coeff s : ℤ):ℂ)‖

lemma size_pos {Q : Poly k} {s : E k} (hs : s ∈ Q.support) : 0 < size Q s :=
  norm_pos_iff.mpr (by exact_mod_cast mem_support_iff.mp hs)

def layer (Q : Poly k) (b : Fin k → ℕ) (v : E k) (N : ℕ) (z : Fin k → ℂ)
    (t : ℂ) (s : E k) : ℂ :=
  ((Q.coeff s : ℤ):ℂ) * (tone z s)^N * t^(N * wt b v - N * wt b s)

lemma layer_norm (Q : Poly k) (b : Fin k → ℕ) (v : E k) (N : ℕ)
    {z : Fin k → ℂ} (hz : Phase z) (t : ℂ) (s : E k) :
    ‖layer Q b v N z t s‖ = size Q s * ‖t‖^(N * wt b v - N * wt b s) := by
  simp [layer,size,norm_pow,tone_unit hz]

variable [NeZero M]

lemma tone_grid {c : Fin k → ℕ} {U : ZMod M → Fin k → ℂ}
    (hU : ∀ i l, U i l ^ N = grid c i l) (i : ZMod M) (s : E k) :
    (tone (U i) s)^N = ch (freq M c s * i) := by
  rw [← grid_formula]
  unfold tone
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro l _
  rw [← pow_mul, mul_comm, pow_mul,hU]

lemma sampled (Q : Poly k) (b : Fin k → ℕ) (v : E k)
    (z : Fin k → ℂ) (t : ℂ) (hN : 0 < N)
    {c : Fin k → ℕ} {U : ZMod M → Fin k → ℂ}
    (hU : ∀ i l, U i l ^ N = grid c i l) :
    sample (expand N Q) b (wt b (N • v)) z U t =
      waves Q.support (freq M c) (layer Q b v N z t) := by
  funext i j
  unfold sample waves
  rw [rev_eval,support_expand _ hN.ne', Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro s _
    rw [coeff_expand_smul _ hN.ne',wt_smul,wt_smul,tone_smul,tone_patch,
        mul_pow,mul_pow,← map_pow,tone_grid hU,tone_grid hU,conj_ch,← neg_mul]
    unfold layer
    ring
  · intro s _ u _ h
    exact (nsmul_right_inj hN.ne').mp h

lemma sampled_lower {Q : Poly k} {b : Fin k → ℕ} {v : E k} (hv : Top Q b v)
    {z : Fin k → ℂ} (hz : Phase z) (t : ℂ) (hN : 0 < N)
    {c : Fin k → ℕ} {U : ZMod M → Fin k → ℂ} (hc : Set.InjOn (freq M c) ↑Q.support)
    (hU : ∀ i l, U i l ^ N = grid c i l) :
    size Q v * (M:ℝ)^2 ≤ gauge (sample (expand N Q) b (wt b (N • v)) z U t) := by
  rw [sampled Q b v z t hN hU]
  have h := waves_lower (a:=layer Q b v N z t) hc hv.1
  simpa only [layer_norm _ _ _ _ hz, Nat.sub_self,pow_zero,mul_one] using h

def Tall (Q : Poly k) (b : Fin k → ℕ) (v : E k) : Prop :=
  Top Q b v ∧ (∀ s ∈ Q.support, wt b s = wt b v → size Q s ≤ size Q v)

lemma tall_exists {Q : Poly k} (hQ : Q ≠ 0) (b : Fin k → ℕ) :
    ∃ v, Tall Q b v := by
  obtain ⟨w,hw⟩ := top_exists hQ b
  let S := Q.support.filter (fun s => wt b s = wt b w)
  have hS : S.Nonempty := ⟨w,Finset.mem_filter.mpr ⟨hw.1,rfl⟩⟩
  obtain ⟨v,hv,hv'⟩ := Finset.exists_max_image S (size Q) hS
  have he := Finset.mem_filter.mp hv
  refine ⟨v,⟨he.1,fun j hj => (hw.2 j hj).trans_eq he.2.symm⟩,?_⟩
  exact fun s hs h => hv' s (Finset.mem_filter.mpr ⟨hs,h.trans he.2⟩)

lemma sampled_upper {Q : Poly k} {b : Fin k → ℕ} {v : E k} (hv : Tall Q b v)
    {z : Fin k → ℂ} (hz : Phase z) {t : ℂ} (ht : ‖t‖ ≤ 1) (hN : 0 < N)
    {c : Fin k → ℕ} {U : ZMod M → Fin k → ℂ} (hc : Set.InjOn (freq M c) ↑Q.support)
    (hU : ∀ i l, U i l ^ N = grid c i l)
    (hsmall : ∀ s ∈ Q.support, size Q s * ‖t‖^N ≤ size Q v) :
    gauge (sample (expand N Q) b (wt b (N • v)) z U t) ≤ size Q v * (M:ℝ)^2 := by
  rw [sampled Q b v z t hN hU]
  apply waves_upper (size_pos hv.1.1).le hc
  intro s hs
  rw [layer_norm _ _ _ _ hz]
  rcases (hv.1.2 s hs).eq_or_lt with he|hl
  · rw [he,Nat.sub_self,pow_zero,mul_one]
    exact hv.2 s hs he
  · have hn : N ≤ N * wt b v - N * wt b s := by
      rw [← Nat.mul_sub]
      exact Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hl)
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (norm_nonneg t) ht hn) (size_pos hs).le) (hsmall s hs)

end
end Spacing

/- A dimension-free perturbation bound and the scalar maximum principle.
-/
namespace Spacing
open Polynomial
open scoped ComplexConjugate
noncomputable section
variable {k : ℕ} {J I : Type} [Fintype J]

def mass (P : Poly k) : ℝ := ∑ s ∈ P.support, size P s

lemma mass_nonneg (P : Poly k) : 0 ≤ mass P :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma pair_terms (S : Finset I) (a : I → ℂ) (A : I → J → J → ℂ)
    (u v : J → ℂ) :
    pair (fun i j => ∑ s ∈ S, a s * A s i j) u v =
    ∑ s ∈ S, a s * pair (A s) u v := by
  simp only [pair, Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=S)]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma pair_diff (A B : J → J → ℂ) (a : ℂ) (u v : J → ℂ) :
    pair A u v - a * pair B u v = pair (fun i j => A i j - a*B i j) u v := by
  rw [← pair_const]
  simp only [pair,mul_sub,sub_mul,Finset.sum_sub_distrib]

lemma perturb {P : Poly k} {b : Fin k → ℕ} {D : ℕ} {δ : ℝ} (hd : 0 < δ)
    {z : Fin k → ℂ} (hz : Phase z) {U : J → Fin k → ℂ}
    (hU : ∀ i, Phase (U i)) (hclose : ∀ i, ∀ s ∈ P.support, ‖tone (U i) s-1‖ ≤ δ)
    {t : ℂ} (ht : ‖t‖ ≤ 1) {A G : J → J → ℂ}
    (hA : ∀ i j, A i j = sample P b D z U t i j * G i j)
    {u v : J → ℂ} (hu : Good u) (hv : Good v) :
    ‖pair A u v - (revP P b D z).eval t * pair G u v‖ ≤ mass P * (2*δ) * gauge G := by
  let a := fun s => ((P.coeff s : ℤ):ℂ)*tone z s*t^(D-wt b s)
  let F := fun s i j => (tone (U i) s * conj (tone (U j) s) - 1)*G i j
  have he : (fun i j => A i j - (revP P b D z).eval t * G i j) =
      fun i j => ∑ s ∈ P.support, a s * F s i j := by
    funext i j
    rw [hA,sample,rev_eval,rev_eval,Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [tone_patch]
    unfold a F
    ring
  rw [pair_diff,he,pair_terms]
  apply le_trans (norm_sum_le _ _)
  rw [mass,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro s hs
  rw [norm_mul,mul_assoc]
  have ha : ‖a s‖ ≤ size P s := by
    simp only [a,size,norm_mul,tone_unit hz,mul_one,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)
  have he' : ‖pair (F s) u v‖ ≤ 2*δ*gauge G := by
    apply wave_error G hd hu hv (a:=fun i => tone (U i) s)
      (b:=fun i => conj (tone (U i) s)) (fun i => hclose i s hs)
    · intro i
      simpa using (show ‖conj (tone (U i) s - 1)‖ ≤ δ by
        rw [Complex.norm_conj]; exact hclose i s hs)
    · intro i
      simp [tone_unit (hU i)]
  exact mul_le_mul ha he' (norm_nonneg _) (size_pos hs).le

/-- A small Schur multiplier is incompatible with a persistent top layer. -/
lemma obstruction {r m B : ℝ} (hm : 0 < m) (hB : 0 < B)
    {t : ℂ} (ht : ‖t‖ < r) (ht' : t ≠ 0)
    (p : ℂ[X]) (hp : p.eval t = 0) (hcircle : ∀ w : ℂ, ‖w‖=r → m ≤ ‖p.eval w‖)
    (A : ℂ → J → J → ℂ) (G : J → J → ℂ[X])
    (hupp : ∀ w : ℂ, ‖w‖ = r → gauge (A w) ≤ B)
    (hlow : B ≤ gauge (A t))
    (herr : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ r → ∀ u v : J → ℂ, Good u → Good v →
      ‖pair (A w) u v - p.eval w * pair (fun i j => (G i j).eval w) u v‖ ≤
      m/4 * gauge (fun i j => (G i j).eval w)) : False := by
  let g := fun w i j => (G i j).eval w
  have hbound : gauge (g t) ≤ 2*B/m := by
    apply disc_majorant G ht
    intro w hw
    have hn : w ≠ 0 := norm_ne_zero_iff.mp
      (by rw [hw]; exact ((norm_nonneg t).trans_lt ht).ne')
    have hup : gauge (g w) ≤ (B + m/4 * gauge (g w))/m := by
      apply gauge_le
      intro u v hu hv
      rw [le_div_iff₀ hm,mul_comm]
      refine (mul_le_mul_of_nonneg_right (hcircle w hw) (norm_nonneg _)).trans ?_
      rw [← norm_mul]
      have h := herr w hn hw.le u v hu hv
      have ha := (pair_le _ hu hv).trans (hupp w hw)
      have hsub := norm_sub_le (pair (A w) u v)
        (pair (A w) u v - p.eval w * pair (g w) u v)
      rw [sub_sub_cancel] at hsub
      exact hsub.trans (add_le_add ha h)
    rw [le_div_iff₀ hm] at hup
    rw [le_div_iff₀ hm]
    change gauge (g w) * m ≤ 2 * B
    linarith
  have hc : gauge (A t) ≤ m/4 * gauge (g t) := by
    apply gauge_le
    intro u v hu hv
    simpa only [hp,zero_mul,sub_zero] using herr t ht' ht.le u v hu hv
  rw [le_div_iff₀ hm] at hbound
  linarith

end
end Spacing

/- Uniform exponential separation in every direction with an exterior root.
-/
namespace Spacing
open MvPolynomial
noncomputable section
variable {k : ℕ}

lemma one_le_size {P : Poly k} {s : E k} (hs : s ∈ P.support) : 1 ≤ size P s := by
  have hn := mem_support_iff.mp hs
  rw [size,Complex.norm_intCast]
  have h : (1:ℤ) ≤ |P.coeff s| := by
    exact Int.add_one_le_of_lt (abs_pos.mpr hn)
  exact_mod_cast h

lemma sample_factor {P Q G : Poly k} {b : Fin k → ℕ} {u v w : E k} {N : ℕ}
    (hi : Set.InjOn (wt b) ↑P.support) (hu : Top P b u) (hv : Top Q b v) (hw : Top G b w)
    (hN : 0 < N) (hg : expand N Q = P*G)
    {J : Type} (z : Fin k → ℂ) (U : J → Fin k → ℂ) {t : ℂ} (ht : t ≠ 0) (i j : J) :
    sample (expand N Q) b (wt b (N • v)) z U t i j =
      sample P b (wt b u) z U t i j * sample G b (wt b w) z U t i j := by
  have he := top_expand hN hv
  rw [hg] at he
  rw [hg,top_eq he (top_product hi hu hw)]
  exact rev_prod hi hu hw _ ht

def Exponential (P : Poly k) : Prop :=
  ∃ (r : ℝ) (B : ℕ), 0 < r ∧ r < 1 ∧ 0 < B ∧
    ∀ N : ℕ, B ≤ N → ∀ Q : Poly k, Q ≠ 0 → P ∣ expand N Q →
    ∃ s ∈ Q.support, 1 < size Q s * r^N

theorem exponential_of_root {P : Poly k} {b : Fin k → ℕ} {u : E k} {z : Fin k → ℂ}
    (hi : Set.InjOn (wt b) ↑P.support) (hu : Top P b u) (hz : Phase z)
    {a : ℂ} (ha : (fiber P b z).IsRoot a) (hlt : 1 < ‖a‖) : Exponential P := by
  obtain ⟨t,r,m,ht,htr,hr,hm,hzero,hcircle⟩ := exterior_disc hi hu hz ha hlt
  let δ := m / (8 * (mass P + 1))
  have hmP := mass_nonneg P
  have hd : 0 < δ := by unfold δ; positivity
  have he : mass P * (2*δ) ≤ m/4 := by
    unfold δ
    have hc : 0 < 8 * (mass P + 1) := by positivity
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hc]
    linarith
  obtain ⟨B,hB,hroots⟩ := roots_near P.support hd
  refine ⟨r,B,(norm_nonneg t).trans_lt htr,hr,hB,?_⟩
  intro N hNB Q hQ hdvd
  have hN := hB.trans_le hNB
  obtain ⟨G,hg⟩ := hdvd
  have hG : G ≠ 0 := by
    intro h
    exact ((expand_ne_zero hN).mpr hQ) (by rw [hg,h,mul_zero])
  obtain ⟨w,hw⟩ := top_exists hG b
  obtain ⟨v,hv⟩ := tall_exists hQ b
  obtain ⟨M,c,hM,hc⟩ := encoding Q.support
  let : NeZero M := ⟨hM.ne'⟩
  choose U hU hroot hclose using fun i : ZMod M =>
    hroots N hNB (grid c i) (grid_phase c i)
  by_contra! hsmall
  have hs : 0 < size Q v := size_pos hv.1.1
  apply obstruction hm (show 0 < size Q v * (M:ℝ)^2 by positivity) htr ht
    _ hzero hcircle (sample (expand N Q) b (wt b (N • v)) z U)
    (fun i j => revP G b (wt b w) (patch z U i j))
  · intro y hy
    apply sampled_upper hv hz (hy.le.trans hr.le) hN hc hroot
    intro s h
    rw [hy]
    exact (hsmall s h).trans (one_le_size hv.1.1)
  · exact sampled_lower hv.1 hz t hN hc hroot
  · intro y hy hyn f g hf hg'
    have h := perturb hd hz hU hclose (hyn.trans hr.le)
      (sample_factor hi hu hv.1 hw hN hg z U hy) hf hg'
    exact h.trans (mul_le_mul_of_nonneg_right he (gauge_nonneg _))

theorem exponential_unit {P : Poly k} (hp : Irreducible P)
    (hn : ¬ OMA.S_mo_466903.IsGenCyclotomic P) (hnc : ¬∃ a : ℤ, P = C a)
    {b : Fin k → ℕ} {u : E k} (hi : Set.InjOn (wt b) ↑P.support)
    (hu : Top P b u) (ht : IsUnit (P.coeff u)) : Exponential P := by
  obtain ⟨z,hz,a,ha,hlt⟩ := exterior hp hn hnc hi hu ht
  exact exponential_of_root hi hu hz ha hlt

theorem Exponential.spaced {P : Poly k} (h : Exponential P) :
    OMA.S_mo_466903.SpacedPolynomialProperty P := by
  obtain ⟨r,B,hr,hr',hB,h⟩ := h
  refine ⟨B,hB,?_⟩
  intro Q hQ hf hd
  obtain ⟨s,_,hs⟩ := h B le_rfl Q hQ hd
  have hle : size Q s ≤ 1 := by
    rcases hf s with h|h|h <;> simp [size,h]
  exact hs.not_ge (mul_le_one₀ hle (pow_nonneg hr.le _) (pow_le_one₀ hr.le hr'.le))

end
end Spacing

/- A valuation argument for a nonunit top coefficient.
-/
namespace Spacing
open MvPolynomial
noncomputable section
variable {k p : ℕ}

def ord (p : ℕ) (a : ℤ) := a.natAbs.factorization p

lemma ord_dvd {a : ℤ} (ha : a ≠ 0) (hp : p.Prime) {n : ℕ} :
    (p:ℤ)^n ∣ a ↔ n ≤ ord p a := by
  rw [← Nat.cast_pow,Int.ofNat_dvd_left]
  exact hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr ha)

lemma ord_mul {a b : ℤ} (p : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ord p (a*b) = ord p a + ord p b := by
  unfold ord
  rw [Int.natAbs_mul,Nat.factorization_mul (Int.natAbs_ne_zero.mpr ha)
    (Int.natAbs_ne_zero.mpr hb),Finsupp.add_apply]

lemma prime_factor {a : ℤ} (ha : ¬ IsUnit a) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ a := by
  have hn : a.natAbs ≠ 1 := by
    intro he
    apply ha
    rw [Int.isUnit_iff]
    simpa [he] using Int.natAbs_eq a
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  exact ⟨p,hp,Int.ofNat_dvd_left.mpr hd⟩

lemma primitive_point {P : Poly k} (hP : Irreducible P)
    (hnc : ¬∃ a : ℤ, P = C a) (hp : p.Prime) :
    ∃ s ∈ P.support, ¬ (p:ℤ) ∣ P.coeff s := by
  by_contra! h
  have hd : C (p:ℤ) ∣ P := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    by_cases hi : i ∈ P.support
    · exact h i hi
    · simp [notMem_support_iff.mp hi]
  obtain ⟨G,hg⟩ := hd
  rcases hP.isUnit_or_isUnit hg with hu|hu
  · have hc := (MvPolynomial.isUnit_iff.mp hu).1
    simp only [coeff_C, ↓reduceIte] at hc
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit hc
  · obtain ⟨a,_,ha⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    exact hnc ⟨(p:ℤ)*a, by rw [hg,ha,map_mul]⟩

def PrimeTop (P : Poly k) (p : ℕ) (b : Fin k → ℕ) (s : E k) : Prop :=
  s ∈ P.support ∧ ¬ (p:ℤ) ∣ P.coeff s ∧
  ∀ i ∈ P.support, ¬ (p:ℤ) ∣ P.coeff i → wt b i ≤ wt b s

lemma prime_top {P : Poly k} (hP : Irreducible P) (hnc : ¬∃ a : ℤ, P = C a)
    (hp : p.Prime) (b : Fin k → ℕ) : ∃ s, PrimeTop P p b s := by
  let S := P.support.filter (fun s => ¬(p:ℤ) ∣ P.coeff s)
  obtain ⟨i,hi,hi'⟩ := primitive_point hP hnc hp
  have hS : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hi'⟩⟩
  obtain ⟨s,hs,hs'⟩ := Finset.exists_max_image S (wt b) hS
  have ht := Finset.mem_filter.mp hs
  exact ⟨s,ht.1,ht.2,fun j hj hj' => hs' j (Finset.mem_filter.mpr ⟨hj,hj'⟩)⟩

def cost (G : Poly k) (p D : ℕ) (b : Fin k → ℕ) (w t : E k) : ℕ :=
  wt b w - wt b t + (D+1) * ord p (G.coeff t)

lemma higher_order {P G : Poly k} {b : Fin k → ℕ} {u w s t : E k}
    (hi : Set.InjOn (wt b) ↑P.support) (hu : Top P b u) (hw : Top G b w)
    (hs : PrimeTop P p b s) {i j : E k}
    (hcost : cost G p (wt b u) b w t ≤ cost G p (wt b u) b w j)
    (hp : p.Prime) (hh : i ∈ P.support) (hj : j ∈ G.support)
    (he : i + j = s + t) (hn : (i,j) ≠ (s,t)) :
    ord p (G.coeff t) + 1 ≤ ord p (P.coeff i * G.coeff j) := by
  have hx : wt b i ≠ wt b s := by
    intro h
    obtain rfl := hi hh hs.1 h
    obtain rfl := add_left_cancel he
    exact hn rfl
  have he' := congrArg (wt b) he
  rw [wt_add,wt_add] at he'
  have hu' := hu.2 i hh
  have hw' := hw.2 j hj
  rw [ord_mul p (mem_support_iff.mp hh) (mem_support_iff.mp hj)]
  unfold cost at hcost
  rcases lt_or_gt_of_ne hx with h|h
  · have ht : ord p (G.coeff t) < ord p (G.coeff j) := by
      by_contra! hle
      have hmul := Nat.mul_le_mul_left (wt b u+1) hle
      omega
    omega
  · have ht : ord p (G.coeff t) ≤ ord p (G.coeff j) := by
      by_contra! hlt
      have hmul := Nat.mul_le_mul_left (wt b u+1) (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at hmul
      omega
    have hd : (p:ℤ) ∣ P.coeff i := by
      by_contra hd
      exact h.not_ge (hs.2.2 i hh hd)
    have hpos : 1 ≤ ord p (P.coeff i) :=
      (ord_dvd (mem_support_iff.mp hh) hp).mp (by rwa [pow_one])
    omega

end
end Spacing

/- The first nonvanishing coefficient of the convolution away from the top.
-/
namespace Spacing
open MvPolynomial
noncomputable section
variable {k p N : ℕ}

lemma lower_support {P G : Poly k} {b : Fin k → ℕ} {u w s t : E k}
    (hi : Set.InjOn (wt b) ↑P.support) (hu : Top P b u) (hw : Top G b w)
    (hs : PrimeTop P p b s) (ht : t ∈ G.support)
    (hcost : ∀ j ∈ G.support, cost G p (wt b u) b w t ≤ cost G p (wt b u) b w j)
    (hp : p.Prime) : s+t ∈ (P*G).support := by
  let m := (p:ℤ)^(ord p (G.coeff t)+1)
  have hlo : ¬ m ∣ P.coeff s * G.coeff t := by
    have ha := mem_support_iff.mp hs.1
    have hb := mem_support_iff.mp ht
    have he : ord p (P.coeff s) = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h => hs.2.1 (Int.ofNat_dvd_left.mpr h)
    unfold m
    rw [ord_dvd (mul_ne_zero ha hb) hp,ord_mul p ha hb,he]
    omega
  let S := Finset.antidiagonal (s+t)
  let f := fun ij : E k × E k => P.coeff ij.1 * G.coeff ij.2
  have hd : m ∣ ∑ ij ∈ S.erase (s,t), f ij := by
    apply Finset.dvd_sum
    rintro ⟨i,j⟩ hij
    obtain ⟨hn,he⟩ := Finset.mem_erase.mp hij
    have he' : i+j=s+t := Finset.mem_antidiagonal.mp he
    by_cases h : i ∈ P.support
    · by_cases g : j ∈ G.support
      · exact (ord_dvd (mul_ne_zero (mem_support_iff.mp h) (mem_support_iff.mp g)) hp).mpr
          (higher_order hi hu hw hs (hcost j g) hp h g he' hn)
      · simp [f,notMem_support_iff.mp g]
    · simp [f,notMem_support_iff.mp h]
  rw [mem_support_iff,coeff_mul]
  change ∑ ij ∈ S, f ij ≠ 0
  rw [← Finset.sum_erase_add S f (show (s,t) ∈ S from Finset.mem_antidiagonal.mpr rfl)]
  intro h
  exact hlo ((dvd_add_right hd).mp (by rw [h];exact dvd_zero _))

lemma spacing_gap {Q : Poly k} {b : Fin k → ℕ} {i j : E k} (hN : 0 < N)
    (hi : i ∈ (expand N Q).support) (hj : j ∈ (expand N Q).support)
    (h : wt b i < wt b j) : wt b i + N ≤ wt b j := by
  rw [support_expand _ hN.ne'] at hi hj
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hj
  rw [wt_smul,wt_smul] at h ⊢
  have hl := Nat.lt_of_mul_lt_mul_left h
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ hl

lemma top_valuation {P G Q : Poly k} {b : Fin k → ℕ} {u w s : E k}
    (hi : Set.InjOn (wt b) ↑P.support) (hu : Top P b u) (hw : Top G b w)
    (hs : PrimeTop P p b s) (hp : p.Prime) (hd : (p:ℤ) ∣ P.coeff u)
    (hN : 0<N) (hg : expand N Q = P*G) :
    N < (wt b u+1) * ord p ((P*G).coeff (u+w)) := by
  obtain ⟨t,ht,ht'⟩ := G.support.exists_min_image (cost G p (wt b u) b w) ⟨w,hw.1⟩
  have hmem := lower_support hi hu hw hs ht ht' hp
  have hlt : wt b s < wt b u :=
    lt_of_le_of_ne (hu.2 s hs.1) fun h => hs.2.1 (by rwa [hi hs.1 hu.1 h])
  have hlt' : wt b (s+t) < wt b (u+w) := by
    rw [wt_add,wt_add]
    exact Nat.add_lt_add_of_lt_of_le hlt (hw.2 t ht)
  have htop := (top_product hi hu hw).1
  rw [← hg] at hmem htop
  have hgap := spacing_gap hN hmem htop hlt'
  rw [wt_add,wt_add] at hgap
  have hc := ht' w hw.1
  unfold cost at hc
  rw [top_coeff hi hu hw,ord_mul p (mem_support_iff.mp hu.1) (mem_support_iff.mp hw.1)]
  have hp0 : 1 ≤ ord p (P.coeff u) :=
    (ord_dvd (mem_support_iff.mp hu.1) hp).mp (by rwa [pow_one])
  have hm := Nat.mul_le_mul_left (wt b u+1) hp0
  rw [mul_one] at hm
  rw [Nat.mul_add]
  omega

end
end Spacing

/- Exponential growth in the nonarchimedean case and assembly of the growth theorem.
-/
namespace Spacing
open MvPolynomial
noncomputable section
variable {k p N D : ℕ}

lemma ord_size {Q : Poly k} {s : E k} (hs : s ∈ Q.support) (hp : p.Prime) :
    (p:ℝ)^ord p (Q.coeff s) ≤ size Q s := by
  have hn := mem_support_iff.mp hs
  have h := (ord_dvd hn hp (n:=ord p (Q.coeff s))).mpr le_rfl
  rw [← Nat.cast_pow,Int.ofNat_dvd_left] at h
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) h
  rw [size,Complex.norm_intCast]
  have hl' : ((p^ord p (Q.coeff s) : ℕ):ℤ) ≤ |Q.coeff s| := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hl
  exact_mod_cast hl'

theorem exponential_nonunit {P : Poly k} (hp : Irreducible P)
    (hnc : ¬∃ a : ℤ, P = C a) {b : Fin k → ℕ} {u : E k}
    (hi : Set.InjOn (wt b) ↑P.support) (hu : Top P b u) (ht : ¬ IsUnit (P.coeff u)) :
    Exponential P := by
  obtain ⟨p,hp',hd⟩ := prime_factor ht
  obtain ⟨s,hs⟩ := prime_top hp hnc hp' b
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp'.one_lt
  obtain ⟨q,hq,hq',hq''⟩ := exists_pow_btwn (Nat.succ_ne_zero (wt b u)) hp1 (one_pos.trans hp1)
  have hq1 : 1 < q := by
    by_contra! hle
    exact hq'.not_ge (pow_le_one₀ hq.le hle)
  refine ⟨q⁻¹,1,inv_pos.mpr hq, inv_lt_one_of_one_lt₀ hq1, one_pos,?_⟩
  intro N hN Q hQ hdvd
  obtain ⟨G,hg⟩ := hdvd
  have hG : G ≠ 0 := by
    intro h
    exact ((expand_ne_zero hN).mpr hQ) (by rw [hg,h,mul_zero])
  obtain ⟨w,hw⟩ := top_exists hG b
  have hval := top_valuation hi hu hw hs hp' hd hN hg
  have htop := (top_product hi hu hw).1
  rw [← hg,support_expand _ (show N ≠ 0 from Nat.ne_of_gt hN)] at htop
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp htop
  rw [← hg,← he,coeff_expand_smul _ (show N ≠ 0 from Nat.ne_of_gt hN)] at hval
  refine ⟨v,hv,?_⟩
  rw [inv_pow,← div_eq_mul_inv,one_lt_div (pow_pos hq N)]
  have h := pow_lt_pow_right₀ hq1 hval
  rw [pow_mul] at h
  exact h.trans_le ((pow_le_pow_left₀ (by positivity) hq''.le _).trans (ord_size hv hp'))

theorem exponential {P : Poly k} (hp : Irreducible P)
    (hn : ¬ OMA.S_mo_466903.IsGenCyclotomic P) (hnc : ¬∃ a : ℤ, P = C a) :
    Exponential P := by
  obtain ⟨b,hi⟩ := direction P.support
  obtain ⟨u,hu⟩ := top_exists hp.ne_zero b
  by_cases ht : IsUnit (P.coeff u)
  · exact exponential_unit hp hn hnc hi hu ht
  · exact exponential_nonunit hp hnc hi hu ht

end
end Spacing

/- The exact statement from the Left to Solve formalization by @grokbotmath,
   https://github.com/lefttosolve2/open-math-agents/blob/818fd5a81e0e2b4848b2125e621a6a5e545b21f3/statements/mo-466903.lean
   Original question by Erschler, Frisch and Rychnovsky. Posted by H. A. Helfgott.
   Proof by ChatGPT/Codex. Directed by Willy Nilsson. -/
namespace OMA.S_mo_466903
open MvPolynomial Spacing

theorem main : ∀ (k : ℕ) (P : MvPolynomial (Fin k) ℤ), P ≠ 0 → Irreducible P →
    ¬ IsGenCyclotomic P → SpacedPolynomialProperty P := by
  intro k P _ hp hn
  by_cases hnc : ∃ a : ℤ, P = C a
  · exact constant_case hp hnc
  · exact (exponential hp hn hnc).spaced

end OMA.S_mo_466903

/- Genuine Laurent polynomials, with integer exponent vectors and finite support.
-/
namespace Spacing
open MvPolynomial
noncomputable section
variable {k : ℕ}

abbrev Vec (k : ℕ) := Fin k → ℤ
abbrev Laurent (k : ℕ) := AddMonoidAlgebra ℤ (Vec k)

def coord : E k →+ Vec k where
  toFun s := fun i => s i
  map_zero' := by ext; simp
  map_add' s t := by ext; simp

lemma coord_inj : Function.Injective (coord (k:=k)) := by
  intro s t h
  ext i
  exact_mod_cast (show (s i:ℤ)=(t i:ℤ) from congrFun h i)

def inc : Poly k →+* Laurent k := AddMonoidAlgebra.mapDomainRingHom ℤ coord

def mono (s : Vec k) : Laurent k := AddMonoidAlgebra.single s 1

def dilate (n : ℕ) : Laurent k →+* Laurent k :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (nsmulAddMonoidHom n)

lemma inc_inj : Function.Injective (inc (k:=k)) :=
  AddMonoidAlgebra.mapDomain_injective coord_inj

lemma inc_monomial (s : E k) (a : ℤ) :
    inc (monomial s a) = AddMonoidAlgebra.single (coord s) a :=
  AddMonoidAlgebra.mapDomain_single

lemma inc_atom (s : E k) : inc (atom s) = mono (coord s) :=
  inc_monomial s 1

lemma inc_coeff (P : Poly k) (s : E k) : (inc P).coeff (coord s) = P.coeff s :=
  Finsupp.mapDomain_apply coord_inj (AddMonoidAlgebra.coeff P) s

lemma mono_mul (s t : Vec k) : mono s * mono t = mono (s+t) := by
  simp only [mono,AddMonoidAlgebra.single_mul_single,mul_one]

lemma mono_unit (s : Vec k) : IsUnit (mono s) := by
  apply IsUnit.of_mul_eq_one (mono (-s))
  rw [mono_mul,add_neg_cancel]
  exact AddMonoidAlgebra.one_def.symm

lemma dilate_inc (N : ℕ) (P : Poly k) : dilate N (inc P) = inc (expand N P) := by
  conv_lhs => rhs; rhs; rw [P.as_sum]
  conv_rhs => rhs; rhs; rw [P.as_sum]
  rw [map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [expand_monomial,inc_monomial,inc_monomial,map_nsmul]
  exact AddMonoidAlgebra.mapDomain_single

lemma vec_split (v : Vec k) : ∃ s t : E k, v + coord s = coord t := by
  refine ⟨Finsupp.equivFunOnFinite.symm (fun i => (-v i).toNat),
    Finsupp.equivFunOnFinite.symm (fun i => (v i).toNat),?_⟩
  ext i
  change v i + ((-v i).toNat:ℤ) = ((v i).toNat:ℤ)
  omega

lemma clear_laurent (f : Laurent k) : ∃ (s : E k) (P : Poly k),
    f * mono (coord s) = inc P := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0,0,by simp⟩
  | add f g hf hg =>
    obtain ⟨s,P,hP⟩ := hf
    obtain ⟨t,Q,hQ⟩ := hg
    refine ⟨s+t,P * atom t + Q * atom s,?_⟩
    rw [add_mul,map_add,← mono_mul,map_add,map_mul,map_mul,inc_atom,inc_atom,← hP,← hQ]
    ring
  | single v a =>
    obtain ⟨s,t,he⟩ := vec_split v
    refine ⟨s,monomial t a,?_⟩
    rw [mono,AddMonoidAlgebra.single_mul_single,mul_one,inc_monomial,he]

lemma shifted_coeff {f : Laurent k} {s : E k} {P : Poly k}
    (h : f * mono (coord s) = inc P) (t : E k) :
    P.coeff t = f.coeff (coord t - coord s) := by
  rw [← inc_coeff,← h,mono,AddMonoidAlgebra.coeff_mul_single_apply,mul_one,sub_eq_add_neg]

end
end Spacing

/- Extract a nonunit ordinary factor and descend divisibility.
-/
namespace Spacing
open MvPolynomial OMA.S_mo_466903
noncomputable section
variable {k : ℕ}

def LGen (f : Laurent k) : Prop :=
  Irreducible f ∧ ∃ s t : Vec k, s ≠ t ∧ f ∣ mono s - mono t

def LSpaced (f : Laurent k) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ g : Laurent k, g ≠ 0 →
    (∀ s, g.coeff s = -1 ∨ g.coeff s = 0 ∨ g.coeff s = 1) → ¬ f ∣ dilate N g

lemma pick_factor (P : Poly k) (hP : P ≠ 0) (hn : ¬ IsUnit (inc P)) :
    ∃ R : Poly k, Irreducible R ∧ R ∣ P ∧ ¬ IsUnit (inc R) := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hP rfl).elim
  | unit u hu => exact (hn (hu.map inc)).elim
  | mul A R hA hR ih =>
    by_cases h : IsUnit (inc R)
    · have hNA : ¬ IsUnit (inc A) := fun hu => hn (by rw [map_mul];exact h.mul hu)
      obtain ⟨S,hS,hd,hN⟩ := ih hA hNA
      exact ⟨S,hS,dvd_mul_of_dvd_right hd R,hN⟩
    · exact ⟨R,hR,dvd_mul_right R A,h⟩

lemma ordinary_factor {f : Laurent k} (hf : Irreducible f) (hn : ¬ LGen f) :
    ∃ P : Poly k, Irreducible P ∧ ¬ IsGenCyclotomic P ∧ inc P ∣ f ∧ f ∣ inc P := by
  obtain ⟨s,Q,hQ⟩ := clear_laurent f
  have hU := mono_unit (coord s)
  have hnQ : Q ≠ 0 := by
    intro h
    have hz : f * mono (coord s) = 0 := by rw [hQ,h,map_zero]
    exact hf.ne_zero (hU.mul_right_cancel (by rw [hz,zero_mul]))
  have hNQ : ¬ IsUnit (inc Q) := fun h =>
    hf.not_isUnit (isUnit_of_mul_isUnit_left (hQ.symm ▸ h))
  obtain ⟨P,hP,hd,hN⟩ := pick_factor Q hnQ hNQ
  have hdf : inc P ∣ f := hU.dvd_mul_right.mp (by rw [hQ];exact map_dvd inc hd)
  have hfd : f ∣ inc P := by
    obtain ⟨A,hA⟩ := hdf
    have hu := (hf.isUnit_or_isUnit hA).resolve_left hN
    exact hu.dvd_mul_right.mp (dvd_of_eq hA)
  refine ⟨P,hP,?_,hdf,hfd⟩
  rintro ⟨_,u,v,huv,hdiv⟩
  apply hn
  refine ⟨hf,coord u,coord v,fun h => huv (coord_inj h),dvd_trans hfd ?_⟩
  have hm := map_dvd inc hdiv
  rw [map_sub,inc_monomial,inc_monomial] at hm
  exact hm

lemma descend {P Q : Poly k} (hp : Irreducible P) (hn : ¬ IsGenCyclotomic P)
    (h : inc P ∣ inc Q) : P ∣ Q := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨s,R,hR⟩ := clear_laurent g
  have he : Q * atom s = P * R := by
    apply inc_inj
    rw [map_mul,map_mul,inc_atom,hg,mul_assoc,hR]
  exact (hp.prime.dvd_or_dvd (show P ∣ Q * atom s from ⟨_,he⟩)).resolve_right (no_atom hp hn s)

lemma descend_expand {f g : Laurent k} {P Q : Poly k} {s : E k} {N : ℕ}
    (hp : Irreducible P) (hn : ¬ IsGenCyclotomic P) (hdf : inc P ∣ f)
    (hq : g * mono (coord s) = inc Q) (hd : f ∣ dilate N g) : P ∣ expand N Q := by
  apply descend hp hn
  rw [← dilate_inc,← hq,map_mul]
  exact dvd_mul_of_dvd_left (dvd_trans hdf hd) _

lemma clear_nonzero {g : Laurent k} {Q : Poly k} {s : E k} (hg : g ≠ 0)
    (hq : g * mono (coord s) = inc Q) : Q ≠ 0 := by
  intro he
  apply hg
  apply (mono_unit (coord s)).mul_right_cancel
  rw [hq,he,map_zero,zero_mul]

end
end Spacing

/- Answer to the Laurent question and its converse.
-/
namespace Spacing
open MvPolynomial
noncomputable section
variable {k : ℕ}

theorem laurent_main {f : Laurent k} (hf : Irreducible f) (hn : ¬ LGen f) :
    LSpaced f := by
  obtain ⟨P,hP,hN,hdf,_⟩ := ordinary_factor hf hn
  obtain ⟨N,hN',h⟩ := OMA.S_mo_466903.main k P hP.ne_zero hP hN
  refine ⟨N,hN',?_⟩
  intro g hg hflat hd
  obtain ⟨s,Q,hq⟩ := clear_laurent g
  apply h Q (clear_nonzero hg hq) _ (descend_expand hP hN hdf hq hd)
  intro j
  rw [shifted_coeff hq]
  exact hflat _

theorem laurent_exponential {f : Laurent k} (hf : Irreducible f) (hn : ¬ LGen f)
    (hnc : ∀ a : ℤ, a ≠ 0 → ¬ f ∣ inc (C a)) :
    ∃ (r : ℝ) (B : ℕ), 0 < r ∧ r < 1 ∧ 0 < B ∧
      ∀ N : ℕ, B ≤ N → ∀ g : Laurent k, g ≠ 0 → f ∣ dilate N g →
      ∃ j : Vec k, 1 < ‖(g.coeff j:ℂ)‖ * r^N := by
  obtain ⟨P,hP,hN,hdf,hfd⟩ := ordinary_factor hf hn
  have hc : ¬ ∃ a : ℤ, P = C a := by
    rintro ⟨a,rfl⟩
    exact hnc a (fun h => hP.ne_zero (by rw [h,map_zero])) hfd
  obtain ⟨r,B,hr,hr',hB,h⟩ := exponential hP hN hc
  refine ⟨r,B,hr,hr',hB,?_⟩
  intro N hNB g hg hd
  obtain ⟨s,Q,hq⟩ := clear_laurent g
  obtain ⟨j,_,hj⟩ := h N hNB Q (clear_nonzero hg hq) (descend_expand hP hN hdf hq hd)
  rw [size,shifted_coeff hq] at hj
  exact ⟨_,hj⟩

lemma mono_pow (s : Vec k) (N : ℕ) : mono s ^ N = mono (N • s) := by
  induction N with
  | zero => rw [pow_zero,zero_smul];exact AddMonoidAlgebra.one_def
  | succ N ih => rw [pow_succ,ih,mono_mul,succ_nsmul]

lemma dilate_mono (s : Vec k) (N : ℕ) : dilate N (mono s) = mono s ^ N := by
  rw [mono_pow]
  exact AddMonoidAlgebra.mapDomain_single

theorem laurent_iff {f : Laurent k} (hf : Irreducible f) : LSpaced f ↔ ¬ LGen f := by
  refine ⟨?_,laurent_main hf⟩
  rintro ⟨N,_,h⟩ ⟨_,s,t,hs,hd⟩
  have hn : mono s - mono t ≠ 0 := by
    intro he
    have hh := congrArg (fun a : Laurent k => a.coeff s) he
    simp [mono,hs] at hh
  apply h (mono s - mono t) hn
  · intro j
    simp [mono,Finsupp.single_apply]
    split_ifs <;> norm_num
  · rw [map_sub,dilate_mono,dilate_mono]
    exact dvd_trans hd (sub_dvd_pow_sub_pow _ _ _)

end
end Spacing

/- Separate two translated copies of a dilated support. This permits repeated factors.
-/
namespace Spacing
open MvPolynomial OMA.S_mo_466903
open scoped Pointwise
noncomputable section
variable {k L : ℕ}

lemma translate_flat {P : Poly k} (h : Flat P) (s : E k) : Flat (atom s * P) := by
  intro i
  rw [atom,coeff_monomial_mul',one_mul]
  split
  · exact h _
  · simp

lemma translated_entry {P : Poly k} {i s : E k} (h : i ∈ (atom s * P).support) :
    ∃ j ∈ P.support, s+j = i := by
  obtain ⟨a,ha,j,hj,he⟩ := Finset.mem_add.mp (support_mul _ _ h)
  have he' : a = s := Finset.mem_singleton.mp (support_monomial_subset ha)
  exact ⟨j,hj,he' ▸ he⟩

lemma translate_residue {P : Poly k} {i s : E k} (b : Fin k → ℕ)
    (hs : wt b s < L) (h : i ∈ (atom s * expand L P).support) :
    wt b i % L = wt b s := by
  obtain ⟨j,hj,rfl⟩ := translated_entry h
  have hL : 0 < L := (Nat.zero_le _).trans_lt hs
  rw [support_expand _ hL.ne'] at hj
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hj
  rw [wt_add,wt_smul,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hs]

lemma separate_two {P : Poly k} (h : Flat P) {s t : E k} (hst : s ≠ t) :
    ∃ L : ℕ, 0 < L ∧ Flat ((atom s - atom t) * expand L P) := by
  obtain ⟨b,hb⟩ := direction {s,t}
  let L := wt b s + wt b t + 1
  have hL : 0 < L := Nat.succ_pos _
  have hs : wt b s < L := by unfold L;omega
  have ht : wt b t < L := by unfold L;omega
  have hf := flat_expand h hL
  refine ⟨L,hL,?_⟩
  intro i
  rw [sub_mul,coeff_sub]
  by_cases hi : i ∈ (atom s * expand L P).support
  · have hn : i ∉ (atom t * expand L P).support := by
      intro hj
      apply hst
      exact hb (by simp) (by simp) ((translate_residue b hs hi).symm.trans (translate_residue b ht hj))
    rw [notMem_support_iff.mp hn,sub_zero]
    exact translate_flat hf s i
  · rw [notMem_support_iff.mp hi,zero_sub]
    rcases translate_flat hf t i with e|e|e <;> simp [e]

lemma expand_atom (N : ℕ) (s : E k) : expand N (atom s) = atom s ^ N := by
  rw [atom,expand_monomial,monomial_pow,one_pow]

def PersistentFlat (P : Poly k) : Prop :=
  ∃ Q : Poly k, Q ≠ 0 ∧ Flat Q ∧ ∀ N : ℕ, 0 < N → P ∣ expand N Q

theorem persistent_step {R P : Poly k} (hR : IsGenCyclotomic R) (hP : PersistentFlat P) :
    PersistentFlat (R * P) := by
  obtain ⟨_,s,t,hst,hd⟩ := hR
  obtain ⟨Q,hQ,hf,h⟩ := hP
  obtain ⟨L,hL,hflat⟩ := separate_two hf hst
  have hne : atom s - atom t ≠ 0 := by
    intro he
    have hc := congrArg (coeff s) he
    simp [atom,coeff_sub,Ne.symm hst] at hc
  refine ⟨_,mul_ne_zero hne ((expand_ne_zero hL).mpr hQ),hflat,?_⟩
  intro N hN
  rw [map_mul,map_sub,expand_atom,expand_atom,← MvPolynomial.expand_mul]
  exact mul_dvd_mul (dvd_trans hd (sub_dvd_pow_sub_pow _ _ _)) (h _ (Nat.mul_pos hN hL))

def Obstruction (P : Poly k) : Prop :=
  ∃ R : Poly k, Irreducible R ∧ ¬ IsGenCyclotomic R ∧ R ∣ P

theorem dichotomy (P : Poly k) (hP : P ≠ 0) : Obstruction P ∨ PersistentFlat P := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hP rfl).elim
  | unit u hu =>
    refine Or.inr ⟨1,one_ne_zero,?_,fun _ _ => hu.dvd⟩
    intro s
    rw [coeff_one]
    split <;> simp
  | mul A R hA hR ih =>
    by_cases h : IsGenCyclotomic R
    · rcases ih hA with ⟨S,hS,hN,hd⟩|hF
      · exact Or.inl ⟨S,hS,hN,dvd_mul_of_dvd_right hd R⟩
      · exact Or.inr (persistent_step h hF)
    · exact Or.inl ⟨R,hR,h,dvd_mul_right R A⟩

theorem classification {P : Poly k} (hP : P ≠ 0) :
    SpacedPolynomialProperty P ↔ Obstruction P := by
  constructor
  · rintro ⟨N,hN,h⟩
    rcases dichotomy P hP with h'|⟨Q,hQ,hf,hd⟩
    · exact h'
    · exact (h Q hQ hf (hd N hN)).elim
  · rintro ⟨R,hR,hN,hd⟩
    obtain ⟨N,hN',h⟩ := OMA.S_mo_466903.main k R hR.ne_zero hR hN
    exact ⟨N,hN',fun Q hQ hf hdiv => h Q hQ hf (dvd_trans hd hdiv)⟩

end
end Spacing

/- Pass the classification, including the fixed simultaneous witness, to the Laurent ring.
-/
namespace Spacing
open MvPolynomial OMA.S_mo_466903
noncomputable section
variable {k : ℕ}

def LFlat (g : Laurent k) : Prop :=
  ∀ s, g.coeff s = -1 ∨ g.coeff s = 0 ∨ g.coeff s = 1

def LPersistentFlat (f : Laurent k) : Prop :=
  ∃ g : Laurent k, g ≠ 0 ∧ LFlat g ∧ ∀ N : ℕ, 0 < N → f ∣ dilate N g

def LObstruction (f : Laurent k) : Prop :=
  ∃ R : Poly k, Irreducible R ∧ ¬ IsGenCyclotomic R ∧ inc R ∣ f

lemma flat_inc {P : Poly k} (h : Flat P) : LFlat (inc P) := by
  intro i
  by_cases hi : i ∈ Set.range (coord (k:=k))
  · obtain ⟨j,rfl⟩ := hi
    rw [inc_coeff]
    exact h _
  · exact Or.inr (Or.inl (Finsupp.mapDomain_of_notMem_range (AddMonoidAlgebra.coeff P) i hi))

theorem laurent_dichotomy (f : Laurent k) (hf : f ≠ 0) :
    LObstruction f ∨ LPersistentFlat f := by
  obtain ⟨s,P,hP⟩ := clear_laurent f
  rcases dichotomy P (clear_nonzero hf hP) with ⟨R,hR,hn,hd⟩|⟨Q,hQ,hflat,hd⟩
  · refine Or.inl ⟨R,hR,hn,(mono_unit (coord s)).dvd_mul_right.mp ?_⟩
    rw [hP]
    exact map_dvd inc hd
  · have hq : inc Q ≠ 0 := fun h => hQ (inc_inj (h.trans (map_zero inc).symm))
    refine Or.inr ⟨inc Q,hq,flat_inc hflat,?_⟩
    intro N hN
    rw [dilate_inc]
    exact dvd_trans (show f ∣ inc P by rw [← hP];exact dvd_mul_right _ _) (map_dvd inc (hd N hN))

theorem laurent_classification {f : Laurent k} (hf : f ≠ 0) :
    LSpaced f ↔ LObstruction f := by
  constructor
  · rintro ⟨N,hN,h⟩
    rcases laurent_dichotomy f hf with h'|⟨g,hg,hflat,hd⟩
    · exact h'
    · exact (h g hg hflat (hd N hN)).elim
  · rintro ⟨P,hP,hN,hdf⟩
    obtain ⟨N,hN',h⟩ := OMA.S_mo_466903.main k P hP.ne_zero hP hN
    refine ⟨N,hN',?_⟩
    intro g hg hflat hd
    obtain ⟨s,Q,hq⟩ := clear_laurent g
    apply h Q (clear_nonzero hg hq) _ (descend_expand hP hN hdf hq hd)
    intro j
    rw [shifted_coeff hq]
    exact hflat _

theorem simultaneous_witness {f : Laurent k} (hf : f ≠ 0) :
    ¬ LSpaced f ↔ LPersistentFlat f := by
  constructor
  · intro hn
    exact (laurent_dichotomy f hf).resolve_left (fun h => hn ((laurent_classification hf).mpr h))
  · rintro ⟨g,hg,hflat,hd⟩ ⟨N,hN,h⟩
    exact h g hg hflat (hd N hN)

end
end Spacing

/- Explicit comparison of the two polynomial rings.
-/
namespace Spacing
open MvPolynomial OMA.S_mo_466903
noncomputable section
variable {k : ℕ}

lemma inc_ne_zero {P : Poly k} (hP : P ≠ 0) : inc P ≠ 0 :=
  fun h => hP (inc_inj (h.trans (map_zero inc).symm))

theorem spacing_equivalence {P : Poly k} (hP : P ≠ 0) :
    SpacedPolynomialProperty P ↔ LSpaced (inc P) := by
  constructor
  · intro h
    obtain ⟨R,hR,hn,hd⟩ := (classification hP).mp h
    exact (laurent_classification (inc_ne_zero hP)).mpr ⟨R,hR,hn,map_dvd inc hd⟩
  · rintro ⟨N,hN,h⟩
    refine ⟨N,hN,?_⟩
    intro Q hQ hf hd
    apply h (inc Q) (inc_ne_zero hQ) (flat_inc hf)
    rw [dilate_inc]
    exact map_dvd inc hd

lemma inc_other_unit {P Q R : Poly k} {a : E k} (hP : P ≠ 0)
    (he : P * atom a = Q*R) (hd : P ∣ Q) : IsUnit (inc R) := by
  obtain ⟨S,hS⟩ := hd
  rw [hS,mul_assoc] at he
  have hh := mul_left_cancel₀ hP he
  have hu := mono_unit (coord a)
  rw [← inc_atom,hh,map_mul] at hu
  exact isUnit_of_mul_isUnit_right hu

theorem inc_irreducible {P : Poly k} (hP : Irreducible P)
    (hn : ¬ IsGenCyclotomic P) : Irreducible (inc P) := by
  constructor
  · intro hu
    exact hP.not_isUnit (isUnit_of_dvd_one (descend hP hn hu.dvd))
  · intro f g hfg
    obtain ⟨s,Q,hQ⟩ := clear_laurent f
    obtain ⟨t,R,hR⟩ := clear_laurent g
    have he : P * atom (s+t) = Q * R := by
      apply inc_inj
      rw [map_mul,map_mul,inc_atom,map_add,← mono_mul,← hQ,← hR,hfg]
      ring
    rcases hP.prime.dvd_or_dvd (show P ∣ Q * R from ⟨_,he.symm⟩) with hd|hd
    · have h := inc_other_unit hP.ne_zero he hd
      rw [← hR] at h
      exact Or.inr (isUnit_of_mul_isUnit_left h)
    · rw [mul_comm Q R] at he
      have h := inc_other_unit hP.ne_zero he hd
      rw [← hQ] at h
      exact Or.inl (isUnit_of_mul_isUnit_left h)

theorem inc_not_gen {P : Poly k} (hP : Irreducible P)
    (hn : ¬ IsGenCyclotomic P) : ¬ LGen (inc P) :=
  (laurent_iff (inc_irreducible hP hn)).mp ((spacing_equivalence hP.ne_zero).mp
    (OMA.S_mo_466903.main k P hP.ne_zero hP hn))

end
end Spacing

/- Intrinsic form of the classification and height bounds with base greater than one. -/
namespace Spacing
open MvPolynomial OMA.S_mo_466903
noncomputable section
variable {k : ℕ}

theorem laurent_intrinsic {f : Laurent k} (hf : f ≠ 0) :
    LSpaced f ↔ ∃ p : Laurent k, Irreducible p ∧ ¬ LGen p ∧ p ∣ f := by
  constructor
  · intro hs
    obtain ⟨P,hP,hn,hd⟩ := (laurent_classification hf).mp hs
    exact ⟨inc P,inc_irreducible hP hn,inc_not_gen hP hn,hd⟩
  · rintro ⟨p,hp,hn,hd⟩
    obtain ⟨N,hN,h⟩ := laurent_main hp hn
    exact ⟨N,hN,fun g hg hflat hdiv => h g hg hflat (dvd_trans hd hdiv)⟩

theorem ordinary_growth {P : Poly k} (hp : Irreducible P)
    (hn : ¬ IsGenCyclotomic P) (hc : ¬ ∃ a : ℤ, P = C a) :
    ∃ (c : ℝ) (B : ℕ), 1 < c ∧ 0 < B ∧
      ∀ N : ℕ, B ≤ N → ∀ Q : Poly k, Q ≠ 0 → P ∣ expand N Q →
      ∃ s ∈ Q.support, c^N < |((Q.coeff s:ℤ):ℝ)| := by
  obtain ⟨r,B,hr,hr',hB,h⟩ := exponential hp hn hc
  refine ⟨r⁻¹,B,(one_lt_inv₀ hr).mpr hr',hB,?_⟩
  intro N hNB Q hQ hd
  obtain ⟨s,hs,hle⟩ := h N hNB Q hQ hd
  refine ⟨s,hs,?_⟩
  rw [size,Complex.norm_intCast] at hle
  rwa [inv_pow,← one_div,div_lt_iff₀ (pow_pos hr N)]

theorem laurent_growth {f : Laurent k} (hf : Irreducible f) (hn : ¬ LGen f)
    (hc : ∀ a : ℤ, a ≠ 0 → ¬ f ∣ inc (C a)) :
    ∃ (c : ℝ) (B : ℕ), 1 < c ∧ 0 < B ∧
      ∀ N : ℕ, B ≤ N → ∀ g : Laurent k, g ≠ 0 → f ∣ dilate N g →
      ∃ j : Vec k, c^N < |(g.coeff j:ℝ)| := by
  obtain ⟨r,B,hr,hr',hB,h⟩ := laurent_exponential hf hn hc
  refine ⟨r⁻¹,B,(one_lt_inv₀ hr).mpr hr',hB,?_⟩
  intro N hNB g hg hd
  obtain ⟨j,hle⟩ := h N hNB g hg hd
  refine ⟨j,?_⟩
  rw [Complex.norm_intCast] at hle
  rwa [inv_pow,← one_div,div_lt_iff₀ (pow_pos hr N)]

theorem ordinary_iff {P : Poly k} (hp : Irreducible P) :
    SpacedPolynomialProperty P ↔ ¬ IsGenCyclotomic P := by
  refine ⟨?_,OMA.S_mo_466903.main k P hp.ne_zero hp⟩
  rintro ⟨N,_,h⟩ ⟨_,s,t,hs,hd⟩
  have hn : atom s - atom t ≠ 0 := by
    intro he
    have hh := congrArg (coeff s) he
    simp [atom,coeff_sub,Ne.symm hs] at hh
  apply h (atom s - atom t) hn
  · intro j
    rw [atom,atom,coeff_sub,coeff_monomial,coeff_monomial]
    split_ifs <;> norm_num
  · rw [map_sub,expand_atom,expand_atom]
    exact dvd_trans hd (sub_dvd_pow_sub_pow _ _ _)

end
end Spacing
#print axioms OMA.S_mo_466903.main
