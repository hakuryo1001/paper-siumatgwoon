import LeanSiumatgwoon.Element

/-!
Up-sets, the factor preorder, and 系.
-/

namespace Simple

variable {S : Type} (M : Simple S)

def Up (x s : S) : Prop := M.const x s

def Factor (x s : S) : Prop := M.toSiumatgwoon.Factors x s

/-- `s` lies in the 系 of `x`: `x` constitutes `s`, and no non-trivial decomposition of `s` has a leaf `x`. -/
def Hai (x s : S) : Prop :=
  M.const x s ∧ ∀ t, M.toSiumatgwoon.IsDecomp t s → t.Nontrivial → x ∉ t.leaves

def HaiSet (G : S → Prop) (s : S) : Prop := ∃ g, G g ∧ M.Hai g s

theorem hai_self (x : S) : M.Hai x x := by
  refine ⟨M.reflex x, ?_⟩
  intro t ht hn hx
  exact M.no_self_factor ht hx hn

theorem comp_mem_up {a b c : S} (h : M.comp a b = some c) : M.Up a c ∧ M.Up b c :=
  M.comp_const a b c h

theorem comp_not_hai_left {a b c : S} (h : M.comp a b = some c) : ¬ M.Hai a c := by
  intro hh
  have heval : M.toSiumatgwoon.eval (.node (.leaf a) (.leaf b)) = some c := by
    simpa [M.toSiumatgwoon.eval_node (M.toSiumatgwoon.eval_leaf a) (M.toSiumatgwoon.eval_leaf b)] using h
  exact hh.2 _ heval (by simp [Tree.Nontrivial]) (by simp)

theorem comp_not_hai_right {a b c : S} (h : M.comp a b = some c) : ¬ M.Hai b c := by
  intro hh
  have heval : M.toSiumatgwoon.eval (.node (.leaf a) (.leaf b)) = some c := by
    simpa [M.toSiumatgwoon.eval_node (M.toSiumatgwoon.eval_leaf a) (M.toSiumatgwoon.eval_leaf b)] using h
  exact hh.2 _ heval (by simp [Tree.Nontrivial]) (by simp)

theorem hai_ext {x y : S} : (∀ s, M.Hai x s ↔ M.Hai y s) ↔ x = y := by
  constructor
  · intro h
    have hyx : M.Hai y x := (h x).mp (M.hai_self x)
    have hxy : M.Hai x y := (h y).mpr (M.hai_self y)
    exact (M.antisym y x hyx.1 hxy.1).symm
  · intro h s
    subst h
    rfl

theorem up_antitone {x y : S} : (∀ s, M.Up y s → M.Up x s) ↔ M.const x y := by
  constructor
  · intro h
    exact h y (M.reflex y)
  · intro hxy s hs
    exact M.trans x y s hxy hs

theorem hai_sub_const {x y : S} (h : ∀ s, M.Hai y s → M.Hai x s) : M.const x y :=
  (h y (M.hai_self y)).1

theorem hai_sub_up {a b s : S} (hab : M.const a b) (hs : M.Hai b s) : M.Up a s :=
  M.trans a b s hab hs.1

theorem factor_const {x s : S} (h : M.Factor x s) : M.const x s := by
  obtain ⟨t, ht, hv⟩ := h
  exact M.toSiumatgwoon.factors_constitute ht hv

theorem factor_refl (x : S) : M.Factor x x :=
  ⟨.leaf x, by simp [Siumatgwoon.IsDecomp, Siumatgwoon.eval], by simp⟩

theorem factor_trans {x y z : S} (hxy : M.Factor x y) (hyz : M.Factor y z) : M.Factor x z := by
  obtain ⟨ty, hty, hvx⟩ := hxy
  obtain ⟨tz, htz, hvy⟩ := hyz
  obtain ⟨c, hc⟩ := Zip.exists_zip_of_mem hvy
  refine ⟨c.plug ty, ?_, Zip.mem_leaves_plug c ty hvx⟩
  exact @Siumatgwoon.eval_plug S M.toSiumatgwoon c y z ty (by simpa [hc] using htz) hty

theorem up_eq_hai_factor {a s : S} : M.const a s ↔ M.Hai a s ∨ M.Factor a s := by
  constructor
  · intro h
    classical
    by_cases hfac : ∃ t, M.toSiumatgwoon.IsDecomp t s ∧ t.Nontrivial ∧ a ∈ t.leaves
    · obtain ⟨t, ht, -, hv⟩ := hfac
      exact Or.inr ⟨t, ht, hv⟩
    · refine Or.inl ⟨h, ?_⟩
      intro t ht hn hv
      exact hfac ⟨t, ht, hn, hv⟩
  · intro h
    rcases h with h | h
    · exact h.1
    · exact M.factor_const h

theorem elemental_atomic {e : S} (_he : M.IsElemental e) : ∃ a, M.IsAtomic a ∧ M.const a e := by
  obtain ⟨m, hm, -, hmin⟩ := M.exists_strict_min e (fun y => M.const y e) (M.reflex e)
  refine ⟨m, ?_, hm⟩
  intro y hy
  classical
  by_cases hye : y = m
  · exact hye
  · exact False.elim ((hmin y ⟨hy, hye⟩) (M.trans y m e hy hm))

theorem elemental_hai_constituent {e x : S} (he : M.IsElemental e) (hx : M.const x e) :
    M.Hai x e := by
  refine ⟨hx, ?_⟩
  intro t ht hn _
  exact he t ht hn

theorem elemental_in_atomic_hai {e : S} (he : M.IsElemental e) : M.HaiSet M.IsAtomic e := by
  obtain ⟨a, ha, hconst⟩ := M.elemental_atomic he
  exact ⟨a, ha, M.elemental_hai_constituent he hconst⟩

/-- `⟨A⟩ = E` if and only if no compound has an atomic constituent that factors none of its non-trivial decompositions. -/
theorem atomic_hai_eq_elemental :
    (∀ s, M.HaiSet M.IsAtomic s → M.IsElemental s) ↔
      ∀ c a, ¬ M.IsElemental c → M.IsAtomic a → M.const a c →
        ∃ t, M.toSiumatgwoon.IsDecomp t c ∧ t.Nontrivial ∧ a ∈ t.leaves := by
  constructor
  · intro h c a hc ha hconst
    classical
    apply Classical.byContradiction
    intro hno
    have hhai : M.Hai a c := by
      refine ⟨hconst, ?_⟩
      intro t ht hn hmem
      exact hno ⟨t, ht, hn, hmem⟩
    exact hc (h c ⟨a, ha, hhai⟩)
  · intro h s ⟨a, ha, hhai⟩
    classical
    by_cases hs : M.IsElemental s
    · exact hs
    · obtain ⟨t, ht, hn, hmem⟩ := h s a hs ha hhai.1
      exact (hhai.2 t ht hn hmem).elim

theorem hai_union (X Y : S → Prop) (s : S) :
    M.HaiSet (fun z => X z ∨ Y z) s ↔ M.HaiSet X s ∨ M.HaiSet Y s := by
  constructor
  · intro ⟨g, hg, hs⟩
    rcases hg with hg | hg
    · exact Or.inl ⟨g, hg, hs⟩
    · exact Or.inr ⟨g, hg, hs⟩
  · intro h
    rcases h with ⟨g, hg, hs⟩ | ⟨g, hg, hs⟩
    · exact ⟨g, Or.inl hg, hs⟩
    · exact ⟨g, Or.inr hg, hs⟩

theorem hai_inter_sub (X Y : S → Prop) {s : S}
    (hs : M.HaiSet (fun z => X z ∧ Y z) s) : M.HaiSet X s ∧ M.HaiSet Y s := by
  obtain ⟨g, hg, hs⟩ := hs
  exact ⟨⟨g, hg.1, hs⟩, ⟨g, hg.2, hs⟩⟩

theorem hai_sub_iterated {x s : S} (hs : M.Hai x s) : M.HaiSet (fun y => M.Hai x y) s :=
  ⟨x, M.hai_self x, hs⟩

theorem up_idem {x s : S} : (∃ y, M.Up x y ∧ M.Up y s) ↔ M.Up x s := by
  constructor
  · intro ⟨y, hxy, hys⟩
    exact M.trans x y s hxy hys
  · intro h
    exact ⟨s, h, M.reflex s⟩

end Simple
