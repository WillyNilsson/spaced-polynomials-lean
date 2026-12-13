import SpacedPolynomials

open MvPolynomial

/-- The expanded conclusion below mentions neither project predicate. -/
example : ∀ (k : ℕ) (P : MvPolynomial (Fin k) ℤ), P ≠ 0 → Irreducible P →
    ¬ (Irreducible P ∧ ∃ s t : Fin k →₀ ℕ, s ≠ t ∧ P ∣ monomial s (1 : ℤ) - monomial t 1) →
    ∃ N : ℕ, 0 < N ∧ ∀ Q : MvPolynomial (Fin k) ℤ, Q ≠ 0 →
    (∀ s, Q.coeff s = -1 ∨ Q.coeff s = 0 ∨ Q.coeff s = 1) → ¬ P ∣ expand N Q :=
  OMA.S_mo_466903.main

/-- The exponential conclusion, spelling out the coefficients and quantifiers. -/
example {k : ℕ} (P : MvPolynomial (Fin k) ℤ) (hp : Irreducible P)
    (hn : ¬ OMA.S_mo_466903.IsGenCyclotomic P) (hc : ¬ ∃ a : ℤ, P = C a) :
    ∃ (r : ℝ) (B : ℕ), 0 < r ∧ r < 1 ∧ 0 < B ∧
      ∀ N : ℕ, B ≤ N → ∀ Q : MvPolynomial (Fin k) ℤ, Q ≠ 0 → P ∣ expand N Q →
      ∃ s ∈ Q.support, 1 < ‖((Q.coeff s : ℤ):ℂ)‖ * r^N :=
  Spacing.exponential hp hn hc

/-- The Laurent equivalence expanded into the integer group algebra. -/
example {k : ℕ} (p : AddMonoidAlgebra ℤ (Fin k → ℤ)) (hp : Irreducible p) :
    (∃ n : ℕ, 0 < n ∧ ∀ g : AddMonoidAlgebra ℤ (Fin k → ℤ), g ≠ 0 →
      (∀ s, g.coeff s = -1 ∨ g.coeff s = 0 ∨ g.coeff s = 1) →
      ¬ p ∣ AddMonoidAlgebra.mapDomainRingHom ℤ (nsmulAddMonoidHom n) g) ↔
    ¬ (Irreducible p ∧ ∃ s t : Fin k → ℤ, s ≠ t ∧
      p ∣ AddMonoidAlgebra.single s 1 - AddMonoidAlgebra.single t 1) :=
  Spacing.laurent_iff hp

/-- A single witness works for all positive integers when spacing fails. -/
example {k : ℕ} (p : AddMonoidAlgebra ℤ (Fin k → ℤ)) (hp : p ≠ 0) (hn : ¬ Spacing.LSpaced p) :
    ∃ g : AddMonoidAlgebra ℤ (Fin k → ℤ), g ≠ 0 ∧
      (∀ s, g.coeff s = -1 ∨ g.coeff s = 0 ∨ g.coeff s = 1) ∧
      ∀ n : ℕ, 0 < n → p ∣ AddMonoidAlgebra.mapDomainRingHom ℤ (nsmulAddMonoidHom n) g :=
  (Spacing.simultaneous_witness hp).mp hn


/-- The Laurent height estimate, expanded into the integer group algebra. -/
example {k : ℕ} (p : AddMonoidAlgebra ℤ (Fin k → ℤ)) (hp : Irreducible p)
    (hn : ¬ (Irreducible p ∧ ∃ s t : Fin k → ℤ, s ≠ t ∧
      p ∣ AddMonoidAlgebra.single s 1 - AddMonoidAlgebra.single t 1))
    (hc : ∀ a : ℤ, a ≠ 0 → ¬ p ∣ AddMonoidAlgebra.single (0 : Fin k → ℤ) a) :
    ∃ (c : ℝ) (B : ℕ), 1 < c ∧ 0 < B ∧
      ∀ N : ℕ, B ≤ N → ∀ g : AddMonoidAlgebra ℤ (Fin k → ℤ), g ≠ 0 →
      p ∣ AddMonoidAlgebra.mapDomainRingHom ℤ (nsmulAddMonoidHom N) g →
      ∃ j : Fin k → ℤ, c^N < |(g.coeff j:ℝ)| := by
  apply Spacing.laurent_growth hp hn
  intro a ha
  have he : Spacing.inc (C a : MvPolynomial (Fin k) ℤ) =
      AddMonoidAlgebra.single (0 : Fin k → ℤ) a := by
    change Spacing.inc (monomial 0 a : MvPolynomial (Fin k) ℤ) = _
    rw [Spacing.inc_monomial,map_zero]
  rw [he]
  exact hc a ha

#print axioms OMA.S_mo_466903.main
#print axioms Spacing.exterior
#print axioms Spacing.exponential_of_root
#print axioms Spacing.top_valuation
#print axioms Spacing.exponential
#print axioms Spacing.laurent_main
#print axioms Spacing.laurent_exponential
#print axioms Spacing.laurent_iff
#print axioms Spacing.classification
#print axioms Spacing.laurent_classification
#print axioms Spacing.simultaneous_witness
#print axioms Spacing.inc_irreducible
#print axioms Spacing.spacing_equivalence
#print axioms Spacing.inc_not_gen
#print axioms Spacing.ordinary_iff
#print axioms Spacing.laurent_intrinsic
#print axioms Spacing.ordinary_growth
#print axioms Spacing.laurent_growth
