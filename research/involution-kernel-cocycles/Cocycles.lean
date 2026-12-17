import Mathlib.LinearAlgebra.Dual.Defs

namespace InvolutionCocycles

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- In characteristic different from two, the value of a cocycle on an
involution is a coboundary. -/
theorem odd_cocycle_coboundary (a : V ≃ₗ[K] V) (v : V)
    (two : (2 : K) ≠ 0) (cocycle : v + a v = 0) :
    ∃ h : V, v = h - a h := by
  have hneg : a v = -v := eq_neg_of_add_eq_zero_right (add_comm v (a v) ▸ cocycle)
  refine ⟨(2 : K)⁻¹ • v, ?_⟩
  rw [map_smul, hneg, smul_neg, sub_neg_eq_add, ← add_smul]
  have hscalar : (2 : K)⁻¹ + (2 : K)⁻¹ = 1 := by
    rw [← two_mul, mul_inv_cancel₀ two]
  rw [hscalar, one_smul]

/-- An involution on an elementary abelian two-group fixes a nonzero element. -/
theorem two_kernel_fixed {M : Type*} [AddCommGroup M] [Nontrivial M]
    (a : M ≃+ M) (two : ∀ x : M, x + x = 0) (aa : Function.Involutive a) :
    ∃ x : M, x ≠ 0 ∧ a x = x := by
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  by_cases fixed : a x = x
  · exact ⟨x, hx, fixed⟩
  · refine ⟨x + a x, ?_, ?_⟩
    · intro hz
      apply fixed
      calc
        a x = x + (x + a x) := by rw [← add_assoc, two, zero_add]
        _ = x := by rw [hz, add_zero]
    · rw [map_add, aa, add_comm]

end InvolutionCocycles

#print axioms InvolutionCocycles.odd_cocycle_coboundary
#print axioms InvolutionCocycles.two_kernel_fixed
