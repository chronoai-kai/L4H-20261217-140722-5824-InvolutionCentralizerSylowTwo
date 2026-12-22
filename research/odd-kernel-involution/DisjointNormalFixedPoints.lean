import OddKernelFixedPoints

namespace InvolutionCentralizer

open scoped commutatorElement

variable {G Q : Type*} [Group G] [Group Q]

private theorem locallyFiniteGroup_of_embedding (f : G →* Q) (injective : Function.Injective f)
    (finiteQ : locallyFiniteGroup Q) : locallyFiniteGroup G := by
  intro S finiteS
  have finiteImage := finiteQ (f '' S) (finiteS.image f)
  rw [← MonoidHom.map_closure] at finiteImage
  exact Finite.of_injective (f.subgroupMap (Subgroup.closure S))
    (fun a b eq => Subtype.ext (injective (congrArg Subtype.val eq)))

/-- Normal subgroups disjoint from their involutive image admit an injective
diagonal homomorphism into the fixed subgroup. -/
theorem exists_diagonal_fixed_embedding (α : MulAut G) (square : ∀ g, α (α g) = g)
    (L : Subgroup G) [L.Normal] (disjoint : L ⊓ L.map α.toMonoidHom = ⊥) :
    ∃ f : L →* fixedSubgroup α, Function.Injective f ∧
      ∀ x, (f x : G) = (x : G) * α x := by
  let R := L.map α.toMonoidHom
  have normalR : R.Normal := (inferInstance : L.Normal).map α.toMonoidHom α.surjective
  have cross (x y : L) : Commute (x : G) (α y) := by
    apply commutatorElement_eq_one_iff_commute.mp
    have mem : ⁅(x : G), α y⁆ ∈ L ⊓ R :=
      Subgroup.commutator_le_inf L R
        (Subgroup.commutator_mem_commutator x.property ⟨y, y.property, rfl⟩)
    rw [show L ⊓ R = ⊥ from disjoint] at mem
    exact Subgroup.mem_bot.mp mem
  let mapToG : L →* G :=
    { toFun := fun x => (x : G) * α x
      map_one' := by simp
      map_mul' := fun x y => by
        change (x : G) * (y : G) * α ((x : G) * (y : G)) =
          ((x : G) * α x) * ((y : G) * α y)
        rw [map_mul, mul_assoc, ← mul_assoc (y : G), (cross y x).eq,
          mul_assoc, ← mul_assoc (x : G)] }
  let f : L →* fixedSubgroup α := mapToG.codRestrict _ fun x => by
    change α ((x : G) * α x) = (x : G) * α x
    rw [map_mul, square, (cross x x).eq]
  refine ⟨f, ?_, fun _ => rfl⟩
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro x hx
  have product : (x : G) * α x = 1 :=
    congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
  have inverse : (x : G) = (α x)⁻¹ := by
    have h := congrArg (fun z : G => z * (α x)⁻¹) product
    simpa [mul_assoc] using h
  have image : (x : G) ∈ R := by
    rw [inverse]
    exact R.inv_mem ⟨x, x.property, rfl⟩
  have mem : (x : G) ∈ (L ⊓ R : Subgroup G) := ⟨x.property, image⟩
  rw [show L ⊓ R = ⊥ from disjoint] at mem
  exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp mem))

theorem locallyFinite_of_disjoint_involutive_image (α : MulAut G)
    (square : ∀ g, α (α g) = g) (L : Subgroup G) [L.Normal]
    (disjoint : L ⊓ L.map α.toMonoidHom = ⊥)
    (fixedFinite : locallyFiniteGroup (fixedSubgroup α)) : locallyFiniteGroup L := by
  obtain ⟨f, injective, _⟩ := exists_diagonal_fixed_embedding α square L disjoint
  exact locallyFiniteGroup_of_embedding f injective fixedFinite

end InvolutionCentralizer

#print axioms InvolutionCentralizer.exists_diagonal_fixed_embedding
#print axioms InvolutionCentralizer.locallyFinite_of_disjoint_involutive_image
