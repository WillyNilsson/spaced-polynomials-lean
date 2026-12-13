import SpacedPolynomials

open MvPolynomial

/-- The expanded conclusion below mentions neither project predicate. -/
theorem Submission.ordinary_question : ∀ (k : ℕ) (P : MvPolynomial (Fin k) ℤ), P ≠ 0 → Irreducible P →
    ¬ (Irreducible P ∧ ∃ s t : Fin k →₀ ℕ, s ≠ t ∧ P ∣ monomial s (1 : ℤ) - monomial t 1) →
    ∃ N : ℕ, 0 < N ∧ ∀ Q : MvPolynomial (Fin k) ℤ, Q ≠ 0 →
    (∀ s, Q.coeff s = -1 ∨ Q.coeff s = 0 ∨ Q.coeff s = 1) → ¬ P ∣ expand N Q :=
  OMA.S_mo_466903.main

/-- The exponential conclusion, spelling out the coefficients and quantifiers. -/
theorem Submission.ordinary_height {k : ℕ} (P : MvPolynomial (Fin k) ℤ) (hp : Irreducible P)
    (hn : ¬ OMA.S_mo_466903.IsGenCyclotomic P) (hc : ¬ ∃ a : ℤ, P = C a) :
    ∃ (r : ℝ) (B : ℕ), 0 < r ∧ r < 1 ∧ 0 < B ∧
      ∀ N : ℕ, B ≤ N → ∀ Q : MvPolynomial (Fin k) ℤ, Q ≠ 0 → P ∣ expand N Q →
      ∃ s ∈ Q.support, 1 < ‖((Q.coeff s : ℤ):ℂ)‖ * r^N :=
  Spacing.exponential hp hn hc

/-- The Laurent equivalence expanded into the integer group algebra. -/
theorem Submission.laurent_irreducible {k : ℕ} (p : AddMonoidAlgebra ℤ (Fin k → ℤ)) (hp : Irreducible p) :
    (∃ n : ℕ, 0 < n ∧ ∀ g : AddMonoidAlgebra ℤ (Fin k → ℤ), g ≠ 0 →
      (∀ s, g.coeff s = -1 ∨ g.coeff s = 0 ∨ g.coeff s = 1) →
      ¬ p ∣ AddMonoidAlgebra.mapDomainRingHom ℤ (nsmulAddMonoidHom n) g) ↔
    ¬ (Irreducible p ∧ ∃ s t : Fin k → ℤ, s ≠ t ∧
      p ∣ AddMonoidAlgebra.single s 1 - AddMonoidAlgebra.single t 1) :=
  Spacing.laurent_iff hp

/-- A single witness works for all positive integers when spacing fails. -/
theorem Submission.laurent_simultaneous {k : ℕ} (p : AddMonoidAlgebra ℤ (Fin k → ℤ)) (hp : p ≠ 0) (hn : ¬ Spacing.LSpaced p) :
    ∃ g : AddMonoidAlgebra ℤ (Fin k → ℤ), g ≠ 0 ∧
      (∀ s, g.coeff s = -1 ∨ g.coeff s = 0 ∨ g.coeff s = 1) ∧
      ∀ n : ℕ, 0 < n → p ∣ AddMonoidAlgebra.mapDomainRingHom ℤ (nsmulAddMonoidHom n) g :=
  (Spacing.simultaneous_witness hp).mp hn


/-- The Laurent height estimate, expanded into the integer group algebra. -/
theorem Submission.laurent_height {k : ℕ} (p : AddMonoidAlgebra ℤ (Fin k → ℤ)) (hp : Irreducible p)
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

/-- The full ordinary classification, including reducible divisors and units. -/
theorem Submission.ordinary_classification {k : ℕ} (P : MvPolynomial (Fin k) ℤ)
    (hP : P ≠ 0) :
    (∃ N : ℕ, 0 < N ∧ ∀ Q : MvPolynomial (Fin k) ℤ, Q ≠ 0 →
      (∀ s, Q.coeff s = -1 ∨ Q.coeff s = 0 ∨ Q.coeff s = 1) →
      ¬ P ∣ expand N Q) ↔
    ∃ R : MvPolynomial (Fin k) ℤ, Irreducible R ∧
      ¬ (Irreducible R ∧ ∃ s t : Fin k →₀ ℕ, s ≠ t ∧
        R ∣ monomial s (1 : ℤ) - monomial t 1) ∧ R ∣ P :=
  Spacing.classification hP

/-- The intrinsic Laurent classification has no ordinary-polynomial bridge in its type. -/
theorem Submission.laurent_classification {k : ℕ}
    (p : AddMonoidAlgebra ℤ (Fin k → ℤ)) (hp : p ≠ 0) :
    (∃ N : ℕ, 0 < N ∧ ∀ g : AddMonoidAlgebra ℤ (Fin k → ℤ), g ≠ 0 →
      (∀ s, g.coeff s = -1 ∨ g.coeff s = 0 ∨ g.coeff s = 1) →
      ¬ p ∣ AddMonoidAlgebra.mapDomainRingHom ℤ (nsmulAddMonoidHom N) g) ↔
    ∃ r : AddMonoidAlgebra ℤ (Fin k → ℤ), Irreducible r ∧
      ¬ (Irreducible r ∧ ∃ s t : Fin k → ℤ, s ≠ t ∧
        r ∣ AddMonoidAlgebra.single s 1 - AddMonoidAlgebra.single t 1) ∧ r ∣ p :=
  Spacing.laurent_intrinsic hp

/-- One ordinary flat witness works simultaneously at every positive dilation. -/
theorem Submission.ordinary_simultaneous {k : ℕ} (P : MvPolynomial (Fin k) ℤ)
    (hP : P ≠ 0) :
    (¬ ∃ N : ℕ, 0 < N ∧ ∀ Q : MvPolynomial (Fin k) ℤ, Q ≠ 0 →
      (∀ s, Q.coeff s = -1 ∨ Q.coeff s = 0 ∨ Q.coeff s = 1) →
      ¬ P ∣ expand N Q) ↔
    ∃ Q : MvPolynomial (Fin k) ℤ, Q ≠ 0 ∧
      (∀ s, Q.coeff s = -1 ∨ Q.coeff s = 0 ∨ Q.coeff s = 1) ∧
      ∀ N : ℕ, 0 < N → P ∣ expand N Q := by
  constructor
  · intro hn
    rcases Spacing.dichotomy P hP with hob | hw
    · exact (hn ((Spacing.classification hP).mpr hob)).elim
    · exact hw
  · rintro ⟨Q, hQ, hflat, hd⟩ ⟨N, hN, h⟩
    exact h Q hQ hflat (hd N hN)

#print axioms Submission.ordinary_question
#print axioms Submission.ordinary_height
#print axioms Submission.laurent_irreducible
#print axioms Submission.laurent_simultaneous
#print axioms Submission.laurent_height
#print axioms Submission.ordinary_classification
#print axioms Submission.laurent_classification
#print axioms Submission.ordinary_simultaneous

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
