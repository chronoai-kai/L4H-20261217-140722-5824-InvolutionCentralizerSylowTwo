import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Subgroup.Centralizer

def locallyFiniteGroup (G : Type*) [Group G] : Prop :=
  ∀ S : Set G, S.Finite → Finite (Subgroup.closure S)

def wishpool_target_prop : Prop :=
  ∀ (G : Type*) [Group G], (∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n = 1) →
    (∃ t : G, t ≠ 1 ∧ t ^ 2 = 1 ∧
      locallyFiniteGroup (Subgroup.centralizer ({t} : Set G)) ∧
      ∃ P : Sylow 2 (Subgroup.centralizer ({t} : Set G)), Nat.card P = 2) →
    locallyFiniteGroup G