import LeanSiumatgwoon.Basic

/-!
Atomic and elemental objects, generators, and the longest decomposition.
-/

namespace Simple

variable {S : Type} (M : Simple S)

def IsElemental (x : S) : Prop :=
  ∀ t, M.toSiumatgwoon.IsDecomp t x → ¬ t.Nontrivial

def IsAtomic (x : S) : Prop :=
  ∀ y, M.const y x → y = x

def IsGenerator (G : S → Prop) : Prop :=
  ∀ x, ∃ t, M.toSiumatgwoon.IsDecomp t x ∧ ∀ v ∈ t.leaves, G v

theorem atomic_elemental {a : S} (ha : M.IsAtomic a) : M.IsElemental a := by
  intro t ht hn
  cases t with
  | leaf _ => simp [Tree.Nontrivial] at hn
  | node l r =>
    simp only [Siumatgwoon.IsDecomp, Siumatgwoon.eval] at ht
    cases hL : M.toSiumatgwoon.eval l with
    | none => simp [hL] at ht
    | some b =>
      cases hR : M.toSiumatgwoon.eval r with
      | none => simp [hL, hR] at ht
      | some c =>
        simp [hL, hR] at ht
        have hb : b = a := ha b (M.comp_const b c a ht).1
        have hc : c = a := ha c (M.comp_const b c a ht).2
        have hcomp : M.comp a a = some a := by simpa [hb, hc] using ht
        have hleaf : M.toSiumatgwoon.eval (.node (.leaf a) (.leaf a)) = some a := by
          simpa [M.toSiumatgwoon.eval_node (M.toSiumatgwoon.eval_leaf a) (M.toSiumatgwoon.eval_leaf a)] using
            hcomp
        exact M.no_self_factor hleaf (by simp) (by simp [Tree.Nontrivial])

theorem elemental_mem_generator {G : S → Prop} (hG : M.IsGenerator G) {e : S}
    (he : M.IsElemental e) : G e := by
  obtain ⟨t, ht, hleaf⟩ := hG e
  cases t with
  | leaf x =>
    have hx : M.toSiumatgwoon.eval (.leaf x) = some e := ht
    simp at hx
    exact hleaf e (by simp [hx])
  | node l r =>
    exact (he (.node l r) ht (by simp [Tree.Nontrivial])).elim

theorem decomp_children {l r : Tree S} {m : S}
    (ht : M.toSiumatgwoon.IsDecomp (.node l r) m) :
    ∃ b c, M.toSiumatgwoon.eval l = some b ∧ M.toSiumatgwoon.eval r = some c ∧
      M.comp b c = some m := by
  simp only [Siumatgwoon.IsDecomp, Siumatgwoon.eval] at ht
  cases hL : M.toSiumatgwoon.eval l with
  | none => simp [hL] at ht
  | some b =>
    cases hR : M.toSiumatgwoon.eval r with
    | none => simp [hL, hR] at ht
    | some c =>
      simp [hL, hR] at ht
      exact ⟨b, c, rfl, rfl, ht⟩

theorem child_ne {l r : Tree S} {b c m : S}
    (hl : M.toSiumatgwoon.eval l = some b) (hr : M.toSiumatgwoon.eval r = some c)
    (hc : M.comp b c = some m) : b ≠ m ∧ c ≠ m := by
  constructor
  · intro hbm
    have heval : M.toSiumatgwoon.eval (.node (.leaf b) r) = some m := by
      simpa [M.toSiumatgwoon.eval_node (M.toSiumatgwoon.eval_leaf b) hr] using hc
    have hmem : m ∈ Tree.leaves (.node (.leaf b) r) := by simp [hbm]
    exact M.no_self_factor heval hmem (by simp [Tree.Nontrivial])
  · intro hcm
    have heval : M.toSiumatgwoon.eval (.node l (.leaf c)) = some m := by
      simpa [M.toSiumatgwoon.eval_node hl (M.toSiumatgwoon.eval_leaf c)] using hc
    have hmem : m ∈ Tree.leaves (.node l (.leaf c)) := by simp [hcm]
    exact M.no_self_factor heval hmem (by simp [Tree.Nontrivial])

theorem exists_elemental_decomp (x : S) :
    ∃ t, M.toSiumatgwoon.IsDecomp t x ∧ ∀ v ∈ t.leaves, M.IsElemental v := by
  classical
  apply Classical.byContradiction
  intro h
  let p : S → Prop := fun y =>
    ¬ ∃ t, M.toSiumatgwoon.IsDecomp t y ∧ ∀ v ∈ t.leaves, M.IsElemental v
  obtain ⟨m, -, hpm, hmin⟩ := M.exists_strict_min x p h
  have hbad : ∃ t, M.toSiumatgwoon.IsDecomp t m ∧ t.Nontrivial := by
    apply Classical.byContradiction
    intro hall
    apply hpm
    refine ⟨.leaf m, ?_, ?_⟩
    · simp [Siumatgwoon.IsDecomp, Siumatgwoon.eval]
    · intro v hv
      simp at hv
      subst hv
      intro t ht hn
      exact hall ⟨t, ht, hn⟩
  obtain ⟨t, ht, hn⟩ := hbad
  cases t with
  | leaf _ => simp [Tree.Nontrivial] at hn
  | node l r =>
    obtain ⟨b, c, hl, hr, hc⟩ := M.decomp_children ht
    have hne := M.child_ne hl hr hc
    have hb_ex : ∃ tb, M.toSiumatgwoon.IsDecomp tb b ∧ ∀ v ∈ tb.leaves, M.IsElemental v := by
      have hnp := hmin b ⟨(M.comp_const b c m hc).1, hne.1⟩
      simpa [p] using Classical.not_not.mp hnp
    have hc_ex : ∃ tc, M.toSiumatgwoon.IsDecomp tc c ∧ ∀ v ∈ tc.leaves, M.IsElemental v := by
      have hnp := hmin c ⟨(M.comp_const b c m hc).2, hne.2⟩
      simpa [p] using Classical.not_not.mp hnp
    obtain ⟨tb, htb, heb⟩ := hb_ex
    obtain ⟨tc, htc, hec⟩ := hc_ex
    apply hpm
    refine ⟨.node tb tc, ?_, ?_⟩
    · simp [Siumatgwoon.IsDecomp, M.toSiumatgwoon.eval_node htb htc, hc]
    · intro v hv
      simp at hv
      rcases hv with hv | hv
      · exact heb v hv
      · exact hec v hv

theorem elementals_generate : M.IsGenerator M.IsElemental :=
  fun x => M.exists_elemental_decomp x

noncomputable def longest (x : S) : Tree S :=
  Classical.choose (M.unique_longest x)

theorem longest_spec (x : S) :
    M.toSiumatgwoon.eval (M.longest x) = some x ∧
    (∀ t, M.toSiumatgwoon.eval t = some x → t.length ≤ (M.longest x).length) ∧
    (∀ t, M.toSiumatgwoon.eval t = some x → t.length = (M.longest x).length →
      t = M.longest x) :=
  Classical.choose_spec (M.unique_longest x)

theorem longest_eval (x : S) : M.toSiumatgwoon.eval (M.longest x) = some x :=
  (M.longest_spec x).1

theorem longest_max {x : S} {t : Tree S} (ht : M.toSiumatgwoon.eval t = some x) :
    t.length ≤ (M.longest x).length :=
  (M.longest_spec x).2.1 t ht

theorem longest_unique {x : S} {t : Tree S} (ht : M.toSiumatgwoon.eval t = some x)
    (hlen : t.length = (M.longest x).length) : t = M.longest x :=
  (M.longest_spec x).2.2 t ht hlen

theorem longest_elemental (x : S) :
    ∀ v ∈ (M.longest x).leaves, M.IsElemental v := by
  intro v hv
  apply Classical.byContradiction
  intro hvn
  have hbad : ∃ t, M.toSiumatgwoon.IsDecomp t v ∧ t.Nontrivial := by
    apply Classical.byContradiction
    intro hall
    apply hvn
    intro t ht hn
    exact hall ⟨t, ht, hn⟩
  obtain ⟨t', ht', hn'⟩ := hbad
  obtain ⟨z, hz⟩ := Zip.exists_zip_of_mem hv
  have hroot := M.longest_eval x
  have heval :=
    @Siumatgwoon.eval_plug S M.toSiumatgwoon z v x t' (by simpa [hz] using hroot) ht'
  have hlen := Siumatgwoon.length_plug z v t'
  have hle := M.longest_max heval
  have hbase : 2 ≤ t'.length := t'.nontrivial_length hn'
  have heq : (z.plug t').length = (M.longest x).length + t'.length - 1 := by
    simpa [hz] using hlen
  omega

theorem longest_of_elemental {e : S} (he : M.IsElemental e) :
    M.longest e = .leaf e := by
  have hn : ¬ (M.longest e).Nontrivial := he _ (M.longest_eval e)
  cases ht : M.longest e with
  | node _ _ => exact (hn (by simp [ht, Tree.Nontrivial])).elim
  | leaf y =>
    have hval := M.longest_eval e
    simp [ht] at hval
    simp [hval]

end Simple
