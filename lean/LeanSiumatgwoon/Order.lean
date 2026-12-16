import LeanSiumatgwoon.Hai

/-!
Mutual constitution, height, Alexandrov opens, joins, and the emergence gap.
-/

namespace Simple

variable {S : Type} (M : Simple S)

def Equiv (a b : S) : Prop := M.const a b ∧ M.const b a

theorem equiv_refl (a : S) : M.Equiv a a := ⟨M.reflex a, M.reflex a⟩

theorem equiv_symm {a b : S} (h : M.Equiv a b) : M.Equiv b a := ⟨h.2, h.1⟩

theorem equiv_trans {a b c : S} (hab : M.Equiv a b) (hbc : M.Equiv b c) : M.Equiv a c :=
  ⟨M.trans a b c hab.1 hbc.1, M.trans c b a hbc.2 hab.2⟩

theorem equiv_eq {a b : S} : M.Equiv a b ↔ a = b := by
  constructor
  · intro h
    exact M.antisym a b h.1 h.2
  · intro h
    subst h
    exact M.equiv_refl a

theorem const_respects {a a' b b' : S} (ha : M.Equiv a a') (hb : M.Equiv b b') :
    M.const a b ↔ M.const a' b' := by
  constructor
  · intro h
    exact M.trans a' a b' (ha.2) (M.trans a b b' h hb.1)
  · intro h
    exact M.trans a a' b (ha.1) (M.trans a' b' b h hb.2)

/-- A descending chain of `n` strict steps, headed by `x`. -/
def HasChain (x : S) (n : Nat) : Prop :=
  ∃ t : List S, M.StrictlyDesc (x :: t) ∧ t.length = n

theorem hasChain_zero (x : S) : M.HasChain x 0 :=
  ⟨[], by simp [StrictlyDesc], rfl⟩

theorem hasChain_bounded (x : S) : ∃ N, ∀ n, M.HasChain x n → n ≤ N := by
  obtain ⟨l, hl⟩ := M.finite_const x
  refine ⟨l.length, ?_⟩
  intro n ⟨t, hd, hlen⟩
  have hmem : ∀ z ∈ x :: t, z ∈ l := by
    intro z hz
    have hzconst : M.const z x := by
      rcases List.mem_cons.mp hz with hzx | hz
      · rw [hzx]
        exact M.reflex x
      · exact (M.later_sConst hd hz).1
    exact (hl z).mp hzconst
  have hlen' := nodup_subset_length (M.desc_nodup hd) hmem
  simp at hlen'
  omega

theorem exists_height (x : S) : ∃ n, M.HasChain x n ∧ ∀ m, M.HasChain x m → m ≤ n := by
  obtain ⟨N, hN⟩ := M.hasChain_bounded x
  exact exists_max_bounded N (M.HasChain x) ⟨0, M.hasChain_zero x⟩ hN

noncomputable def height (x : S) : Nat :=
  Classical.choose (M.exists_height x)

theorem height_spec (x : S) : M.HasChain x (M.height x) ∧ ∀ m, M.HasChain x m → m ≤ M.height x :=
  Classical.choose_spec (M.exists_height x)

theorem height_sConst {a b : S} (h : M.sConst a b) : M.height a < M.height b := by
  obtain ⟨t, hd, hlen⟩ := (M.height_spec a).1
  have hchain : M.HasChain b (M.height a + 1) :=
    ⟨a :: t, by simpa [StrictlyDesc] using And.intro h hd, by simp [hlen]⟩
  have := (M.height_spec b).2 _ hchain
  omega

theorem height_eq_zero_iff {x : S} : M.height x = 0 ↔ M.IsAtomic x := by
  constructor
  · intro h y hy
    classical
    by_cases hye : y = x
    · exact hye
    · have hc : M.HasChain x 1 := ⟨[y], by simpa [StrictlyDesc] using And.intro hy hye, by simp⟩
      have := (M.height_spec x).2 1 hc
      omega
  · intro ha
    obtain ⟨t, hd, hlen⟩ := (M.height_spec x).1
    cases t with
    | nil =>
      simp at hlen
      omega
    | cons y _ =>
      simp [StrictlyDesc] at hd
      exact (hd.1.2 (ha y hd.1.1)).elim

theorem height_comp {a b c : S} (h : M.comp a b = some c) :
    max (M.height a) (M.height b) < M.height c := by
  have hne := M.child_ne (M.toSiumatgwoon.eval_leaf a) (M.toSiumatgwoon.eval_leaf b) h
  have ha : M.sConst a c := ⟨(M.comp_const a b c h).1, hne.1⟩
  have hb : M.sConst b c := ⟨(M.comp_const a b c h).2, hne.2⟩
  have ha' := M.height_sConst ha
  have hb' := M.height_sConst hb
  omega

def Covers (a b : S) : Prop :=
  M.sConst a b ∧ ∀ c, M.sConst a c → ¬ M.sConst c b

def IsOpen (U : S → Prop) : Prop :=
  ∀ x y, U x → M.const x y → U y

theorem up_open (x : S) : M.IsOpen (M.Up x) := by
  intro a b ha hab
  exact M.trans x a b ha hab

theorem up_smallest {U : S → Prop} (hU : M.IsOpen U) {x : S} (hx : U x) {s : S}
    (hs : M.Up x s) : U s :=
  hU x s hx hs

def Monotone {T : Type} (N : Simple T) (f : S → T) : Prop :=
  ∀ a b, M.const a b → N.const (f a) (f b)

theorem monotone_preimage {T : Type} {N : Simple T} {f : S → T} (hf : M.Monotone N f)
    {U : T → Prop} (hU : N.IsOpen U) : M.IsOpen (fun x => U (f x)) := by
  intro a b ha hab
  exact hU (f a) (f b) ha (hf a b hab)

theorem preimage_monotone {T : Type} {N : Simple T} {f : S → T}
    (hf : ∀ U, N.IsOpen U → M.IsOpen (fun x => U (f x))) : M.Monotone N f := by
  intro a b hab
  have hopen : M.IsOpen (fun x => N.Up (f a) (f x)) := hf _ (N.up_open (f a))
  exact hopen a b (N.reflex (f a)) hab

theorem hai_open_iff (x : S) :
    M.IsOpen (fun s => M.Hai x s) ↔ ∀ s, M.Factor x s → s = x := by
  constructor
  · intro hO s hs
    have hconst := M.factor_const hs
    have hhai : M.Hai x s := hO x s (M.hai_self x) hconst
    classical
    by_cases hse : s = x
    · exact hse
    · obtain ⟨t, ht, hv⟩ := hs
      have hn : t.Nontrivial := by
        cases t with
        | leaf y =>
          simp at hv
          simp [Siumatgwoon.IsDecomp, Siumatgwoon.eval] at ht
          exact (hse (hv.trans ht).symm).elim
        | node _ _ => simp [Tree.Nontrivial]
      exact (hhai.2 t ht hn hv).elim
  · intro hF a b ha hab
    refine ⟨M.trans x a b ha.1 hab, ?_⟩
    intro t ht hn hv
    have hfac : M.Factor x b := ⟨t, ht, hv⟩
    have hb : b = x := hF b hfac
    subst hb
    exact M.no_self_factor ht hv hn

def IsLub (z x y : S) : Prop :=
  M.const x z ∧ M.const y z ∧ ∀ w, M.const x w → M.const y w → M.const z w

theorem up_inter_iff_lub {x y z : S} :
    (∀ s, (M.Up x s ∧ M.Up y s) ↔ M.Up z s) ↔ M.IsLub z x y := by
  constructor
  · intro h
    have hz := (h z).mpr (M.reflex z)
    refine ⟨hz.1, hz.2, ?_⟩
    intro w hx hy
    exact (h w).mp ⟨hx, hy⟩
  · intro h s
    constructor
    · intro hs
      exact h.2.2 s hs.1 hs.2
    · intro hs
      exact ⟨M.trans x z s h.1 hs, M.trans y z s h.2.1 hs⟩

theorem comp_upper {a b c : S} (h : M.comp a b = some c) : M.const a c ∧ M.const b c :=
  M.comp_const a b c h

def Em (x s : S) : Prop := M.Up x s ∧ ¬ M.Factor x s

theorem hai_self_or_em {x s : S} : M.Hai x s ↔ s = x ∨ M.Em x s := by
  constructor
  · intro h
    classical
    by_cases hse : s = x
    · exact Or.inl hse
    · refine Or.inr ⟨h.1, ?_⟩
      intro hf
      obtain ⟨t, ht, hv⟩ := hf
      have hn : t.Nontrivial := by
        cases t with
        | leaf y =>
          simp at hv
          simp [Siumatgwoon.IsDecomp, Siumatgwoon.eval] at ht
          exact (hse (hv.trans ht).symm).elim
        | node _ _ => simp [Tree.Nontrivial]
      exact h.2 t ht hn hv
  · intro h
    rcases h with rfl | ⟨hconst, hnf⟩
    · apply M.hai_self
    · refine ⟨hconst, ?_⟩
      intro t ht hn hv
      exact hnf ⟨t, ht, hv⟩

theorem em_empty_forces_atomic
    (h : ∀ x s, ¬ M.Em x s) {e : S} (he : M.IsElemental e) : M.IsAtomic e := by
  obtain ⟨a, ha, hconst⟩ := M.elemental_atomic he
  have hae : a = e := by
    classical
    by_cases hne : a = e
    · exact hne
    · apply False.elim
      apply h a e
      refine ⟨hconst, ?_⟩
      intro hf
      obtain ⟨t, ht, hv⟩ := hf
      have hn : ¬ t.Nontrivial := he t ht
      cases t with
      | leaf y =>
        simp at hv
        simp [Siumatgwoon.IsDecomp, Siumatgwoon.eval] at ht
        exact hne (hv.trans ht)
      | node _ _ => exact hn (by simp [Tree.Nontrivial])
  simpa [hae] using ha

theorem em_push {a b s : S} (hab : M.const a b) (hs : M.Em b s) : M.Up a s :=
  M.trans a b s hab hs.1

end Simple
