import Mathlib
import Target

namespace InvolutionCentralizer

variable {G Q : Type*} [Group G] [Group Q]

/-- The subgroup fixed by an automorphism. -/
def fixedSubgroup (α : MulAut G) : Subgroup G :=
  α.toMonoidHom.eqLocus (MonoidHom.id G)

private theorem mem_fixedSubgroup_iff {α : MulAut G} {g : G} :
    g ∈ fixedSubgroup α ↔ α g = g := Iff.rfl

/-- Fixed elements lift across an equivariant surjection when every kernel element
has finite odd order and the source automorphism squares to the identity. -/
theorem fixedSubgroup_map_eq_of_odd_kernel (f : G →* Q)
    (surjective : Function.Surjective f) (α : MulAut G) (β : MulAut Q)
    (square : ∀ g, α (α g) = g) (equivariant : ∀ g, f (α g) = β (f g))
    (oddKernel : ∀ v ∈ f.ker, ∃ k : ℕ, v ^ (2 * k + 1) = 1) :
    (fixedSubgroup α).map f = fixedSubgroup β := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact mem_fixedSubgroup_iff.mpr ((equivariant u).symm.trans
      (congrArg f (mem_fixedSubgroup_iff.mp hu)))
  · intro hy
    obtain ⟨u, rfl⟩ := surjective y
    let v := u⁻¹ * α u
    have hvKernel : v ∈ f.ker := by
      apply MonoidHom.mem_ker.mpr
      simp only [v, map_mul, map_inv, equivariant, mem_fixedSubgroup_iff.mp hy,
        inv_mul_cancel]
    have hvAction : α v = v⁻¹ := by
      simp only [v, map_mul, map_inv, square, mul_inv_rev, inv_inv]
    obtain ⟨k, hk⟩ := oddKernel v hvKernel
    let w := v ^ (k + 1)
    have hwKernel : w ∈ f.ker := f.ker.pow_mem hvKernel _
    have hwSquare : w * w = v := by
      change v ^ (k + 1) * v ^ (k + 1) = v
      rw [← pow_add, show (k + 1) + (k + 1) = (2 * k + 1) + 1 by omega,
        pow_succ, hk, one_mul]
    have hwAction : α w = w⁻¹ := by
      change α (v ^ (k + 1)) = (v ^ (k + 1))⁻¹
      rw [map_pow, hvAction, inv_pow]
    refine ⟨u * w, mem_fixedSubgroup_iff.mpr ?_, ?_⟩
    · rw [map_mul, hwAction]
      have product : α u = u * (w * w) := by rw [hwSquare]; simp [v]
      rw [product]
      group
    · simp [MonoidHom.mem_ker.mp hwKernel]

private theorem locallyFiniteGroup_of_surjective (f : G →* Q) (onto : Function.Surjective f)
    (hG : locallyFiniteGroup G) : locallyFiniteGroup Q := by
  intro S hS
  let T := Function.surjInv onto '' S
  have hT : T.Finite := hS.image _
  have image : f '' T = S := by
    rw [Set.image_image]
    exact Set.image_congr (fun x _ => Function.rightInverse_surjInv onto x) |>.trans (Set.image_id S)
  have hFinite : Finite (Subgroup.closure T) := hG T hT
  rw [← image, ← MonoidHom.map_closure]
  exact Finite.of_surjective (f.subgroupMap (Subgroup.closure T))
    (f.subgroupMap_surjective (Subgroup.closure T))

/-- Local finiteness of the fixed subgroup descends through an equivariant odd-kernel quotient. -/
theorem locallyFinite_fixedSubgroup_of_odd_kernel (f : G →* Q)
    (surjective : Function.Surjective f) (α : MulAut G) (β : MulAut Q)
    (square : ∀ g, α (α g) = g) (equivariant : ∀ g, f (α g) = β (f g))
    (oddKernel : ∀ v ∈ f.ker, ∃ k : ℕ, v ^ (2 * k + 1) = 1)
    (finiteFixed : locallyFiniteGroup (fixedSubgroup α)) :
    locallyFiniteGroup (fixedSubgroup β) := by
  have hMap := fixedSubgroup_map_eq_of_odd_kernel f surjective α β square equivariant oddKernel
  rw [← hMap]
  exact locallyFiniteGroup_of_surjective (f.subgroupMap (fixedSubgroup α))
    (f.subgroupMap_surjective (fixedSubgroup α)) finiteFixed

end InvolutionCentralizer

#print axioms InvolutionCentralizer.fixedSubgroup_map_eq_of_odd_kernel
#print axioms InvolutionCentralizer.locallyFinite_fixedSubgroup_of_odd_kernel
