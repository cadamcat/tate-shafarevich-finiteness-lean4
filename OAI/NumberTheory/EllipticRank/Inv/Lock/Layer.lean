-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Inv.Lock.Round

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

open scoped Classical

namespace Cabinet

/-- Depth truncation. -/
def trim (C : P.Cabinet) (n : ℕ) : P.Cabinet where
  tokens := C.tokens.filter fun t => t.depth ≤ n
  size := (Finset.card_filter_le ..).trans C.size
  good h := C.good (Finset.mem_filter.mp h).1
  down {f _} h := by
    obtain ⟨h,d⟩ := Finset.mem_filter.mp h
    obtain ⟨sib,arg⟩ := C.down h
    exact ⟨fun b => Finset.mem_filter.mpr ⟨sib b,d⟩,
      fun i => Finset.mem_filter.mpr ⟨arg i,(f.arg_lt i).le.trans d⟩⟩

/-- Both sides of every known fork. -/
def tasks (C : P.Cabinet) : Finset P.Task :=
  (C.tokens.image Catalog.Tok.view).toRight

variable {C : P.Cabinet} {f : P.C.Fork} {n : ℕ}

theorem task_mem {b} : (f,b) ∈ C.tasks ↔ C.Knows f := by
  simp only [tasks, Finset.mem_toRight, Finset.mem_image]
  constructor
  · rintro ⟨t,h,e⟩
    have te : t = f.child b := Catalog.Tok.unroll.injective e
    exact knows_of (te ▸ h)
  · exact fun h => ⟨_,h.child b,rfl⟩

theorem task_card (C : P.Cabinet) : C.tasks.card ≤ P.s.T^3 :=
  Finset.card_toRight_le.trans (Finset.card_image_le.trans C.size)

theorem Knows.truncate (h : C.Knows f) (d : f.depth ≤ n) :
    (C.trim n).Knows f :=
  Finset.mem_filter.mpr ⟨h,d⟩

theorem Knows.feed (h : C.Knows f) (d : f.depth ≤ n+1) :
    Feed (C.trim n) f := by
  have slots : f.src.All (· ∈ (C.trim n).tokens) :=
    fun i => Finset.mem_filter.mpr ⟨h.src i,Nat.le_of_lt_succ ((f.arg_lt i).trans_le d)⟩
  exact ⟨h.good,fits_of_lot slots⟩

/-- All members have depth at most n. -/
def Height (C : P.Cabinet) (n : ℕ) : Prop :=
  ∀ ⦃t⦄, t ∈ C.tokens → t.depth ≤ n

theorem height_J (C : P.Cabinet) : C.Height P.s.J := fun _ h => (C.good h).2

theorem height_trim (C : P.Cabinet) (n : ℕ) : (C.trim n).Height n :=
  fun _ h => (Finset.mem_filter.mp h).2

end Cabinet

namespace Mask

/-- Mask from assigning stamps to tasks. -/
def fromTask (g : P.Task → P.Stamp) : P.Mask where
  tag t := t.view.elim P.tag g
  seed _ := rfl

/-- Just for seeds (dummy stamps elsewhere). -/
def basic (P : Palette) : P.Mask :=
  fromTask fun _ => ⟨0,none,false,0,0,le_rfl⟩

theorem portfolio_congr {α : Shape P.g} (x : Bundle P.C.tokens α) {μ ν : P.Mask}
    (h : x.l.All fun t => μ.tag t = ν.tag t) : μ.portfolio x = ν.portfolio x := by
  let pack (s : x.l.I → P.Stamp) : Bundle P.W α :=
    ⟨.ofFamily (fun i => ⟨(x.l.slot i).shape,s i⟩), x.coords⟩
  exact congrArg pack (show (fun i => μ.tag (x.l.slot i)) =
    (fun i => ν.tag (x.l.slot i)) from funext h)

/-- Use μ through depth n and ν thereafter. -/
def splice (μ ν : P.Mask) (n : ℕ) : P.Mask where
  tag t := if t.depth ≤ n then μ.tag t else ν.tag t
  seed k := by simp [μ.seed]

theorem splice_input (μ ν : P.Mask) {n : ℕ} {f : P.C.Fork} (d : f.depth ≤ n+1) :
    (μ.splice ν n).portfolio f.input = μ.portfolio f.input :=
  portfolio_congr _ fun i => if_pos (Nat.le_of_lt_succ ((f.arg_lt i).trans_le d))

end Mask

namespace Ready

variable {C : P.Cabinet} {μ ν : P.Mask} {x : State W} {d : ℝ}

theorem cert (r : Ready C μ x d) {f} (h : C.Knows f) (b) :
    Certified μ f b x d (μ.tag (f.child b)) :=
  ⟨r.plenty (.inl (h.child b)),r.sharp (.inl (h.child b)),r.witness h b⟩

theorem of_cert (deep : (P.s.T : ℝ)^300 ≤ d)
    (h : ∀ f, C.Knows f → ∀ b, Certified μ f b x d (μ.tag (f.child b))) :
    Ready C μ x d where
  deep := deep
  plenty {t} vt := by
    induction t using Catalog.Tok.induction with
    | seed k => exact plenty_native _ _ (μ.seed_native k)
    | child f b _ => exact (h f vt.knows b).plenty

  sharp {t} vt := by
    induction t using Catalog.Tok.induction with
    | seed k =>
      rw [μ.seed]
      exact le_trans (show P.s.dust ≤ _ by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 : ℝ := Nat.cast (Scale.F P.s)
                                            let q3 := q2⁻¹
                                            let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                            let q5 := Scale.H P.s
                                            let q6 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                                            have q7 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q8 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q7
                                            let q9 := RankCircuits.Cash.Proof.pre q5⁻¹ 1 RankCircuits.Cash.Proof.eps
                                            let q10 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                            have q11 := @RankCircuits.Cash.Proof.ajs ℝ q4 q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                            have q12 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (q5⁻¹)) q8 q11
                                            have q14 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                            have q15 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q14
                                            have q16 := Grains.Proof.lower _ _ _ q15 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                            have q17 := Grains.Proof.lower _ _ _ q16 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                            have q18 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                            have q19 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                            have q20 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q17 q18) (Grains.Proof.head _ _ _ _ q19)
                                            have q21 := Grains.Proof.lower _ _ _ q20 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q19))
                                            have q22 := Grains.Proof.lower _ _ _ q21 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q19)))
                                            have q23 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ q2 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q19)))
                                            have q24 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ q2 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q19)))
                                            have q25 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q22 q23) (Grains.Proof.head _ _ _ _ q24)
                                            have q26 := Grains.Proof.pre_pos _ 1 _ q25 Grains.Proof.eps_pos
                                            have q27 := RankCircuits.Cash.Proof.preR q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q6)
                                            have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q27 rfl
                                            have q29 := RankCircuits.Cash.Proof.preR q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q9)
                                            have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                                            let q31 := RankCircuits.Cash.Proof.pre q5 1 q6
                                            let q32 := RankCircuits.Cash.Proof.pre q5 1 q9
                                            let q33 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32
                                            have q34 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q31) q33
                                            have q35 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q28 q30 q34
                                            have q37 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q9)
                                            have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
                                            have q39 := @RankCircuits.Cash.Proof.ajs ℝ q4 q33 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                            let q40 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
                                            let q41 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q40
                                            have q42 := Grains.Proof.invert q5 q41 q10 q33 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q33) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5)
                                              (@RankCircuits.Cash.Proof.normAtom ℝ q4 (q5⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q26 rfl) q38 q39
                                            have q43 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                            have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q43 rfl
                                            have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q32) (@Eq.refl Bool true)
                                            have q46 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32)
                                            have q47 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q44 q45 q46
                                            have q49 := Grains.Proof.pre_pos _ 1 _ q22 Grains.Proof.eps_pos
                                            let q50 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                            have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q50) rfl
                                            have q52 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q31 RankCircuits.Cash.Proof.eps q31 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q31)
                                            have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q52 (@Eq.refl Bool true)
                                            let q54 := RankCircuits.Cash.Proof.pre q2 1 q31
                                            have q55 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q50) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q54)
                                            have q56 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q51 q53 q55
                                            have q58 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q6)
                                            have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
                                            have q60 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q6)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                            have q61 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q49 rfl) q59 q60
                                            have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q40) rfl
                                            have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q27) rfl
                                            have q64 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q40) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q54)
                                            have q65 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q62 q63 q64
                                            have q67 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q22 q23) (Grains.Proof.head _ _ _ _ q24) 0 1 _ 1 _ _ (Grains.Proof.nil q5) rfl
                                            have q68 := Grains.Proof.step _ _ _ q22 q23 0 0 _ 1000000 RankCircuits.Cash.Proof.eps q40 q67 rfl
                                            have q69 := Grains.Proof.step _ _ _ q21 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 1000000 _
                                              (@Grains.Proof.tail _ _ 64 _ q19))) 1 0 _ 999999999999 RankCircuits.Cash.Proof.eps q40 q68 rfl
                                            have q70 := Grains.Proof.step _ _ _ q20 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q19)) 0 0 _ 999999999999000000 q50 q40 q69 rfl
                                            have q71 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q17 q18) (Grains.Proof.head _ _ _ _ q19) 0 0 _ 999999999999000000000000 q50 q40 q70 rfl
                                            have q72 := Grains.Proof.step _ _ _ q17 q18 0 0 _ 63999999999936000000000000 q50 q40 q71 rfl
                                            have q73 := Grains.Proof.step _ _ _ q16 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                              (Scale.grain P.s))))) 0 0 _ 2047999999997952000000000000 q50 q40 q72 rfl
                                            have q74 := Grains.Proof.step _ _ _ q15 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535999999934464000000000000 q50 q40 q73 rfl
                                            have q75 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q14 0 0 _ 65535999999934464000000000000 q50 q40 q74 rfl
                                            have q76 := Grains.Proof.repay 1000000 65535999999934464000000000000 13 q50 q40 (RankCircuits.Cash.Proof.node q41 (RankCircuits.Cash.Proof.leaf
                                              ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q50)) (Grains.Proof.b_one 1000000 rfl) q75 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q41)
                                            have q77 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                            have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                              (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q40) rfl
                                            have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                              (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q50) rfl
                                            let q80 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50
                                            have q81 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q40) q80
                                            have q82 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q78 q79 q81
                                            have q83 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q76 q77 q82
                                            have q84 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q26 rfl
                                            have q85 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q40 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                              (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                            have q86 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q85 (@RankCircuits.Cash.Proof.aj ℝ q4 q41 q80)
                                            have q87 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q83 q84 q86
                                            have q89 := fun (q1 : ¬Scale.dust P.s ≤ q3) => have q13 := (@RankCircuits.Cash.Proof.certify _ q4 RankCircuits.Cash.Proof.Kind.gt _ _ _ q12 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                              have q36 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q13 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q26 rfl) q35 :); have q48 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q36
                                              (RankCircuits.Cash.Proof.heqMul _ _ _ q42 q47) (@RankCircuits.Cash.Proof.left0 ℝ _ q33 _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q33 _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q32 _ _
                                              (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q57 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q48
                                              (Grains.Proof.pos (⟨1, 0, 0⟩) _ q49 rfl) q56 :); have q66 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q57 (RankCircuits.Cash.Proof.heqMul _ _ _ q61 q65)
                                              (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q54 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                              (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); have q88 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q66 q87
                                              (@RankCircuits.Cash.Proof.both ℝ _ _ _ q41 q80 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q40 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q50 _ _ (@Eq.refl Bool true))
                                              (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q88 :)
                                            exact Classical.byContradiction q89)) (P.prec_low _)
    | child f b _ => exact (h f vt.knows b).sharp
  witness hf b := (h _ hf b).witness

theorem splice {n : ℕ} (r : Ready (C.trim n) μ x d) (height : C.Height (n+1))
    (made : ∀ f, C.Knows f → ∀ b, Certified μ f b x d (ν.tag (f.child b))) :
    Ready C (μ.splice ν n) x d := by
  refine of_cert r.deep (fun f hf b => ?_)
  have ht : f.depth ≤ n+1 := height hf
  have c : Certified μ f b x d ((μ.splice ν n).tag (f.child b)) := by
    simp only [Mask.splice,Catalog.Fork.depth_child]
    split
    · exact r.cert (hf.truncate (by assumption)) b
    · exact made f hf b
  exact ⟨c.plenty,c.sharp, by rw [μ.splice_input ν ht]; exact c.witness⟩

end Ready

namespace Tower

variable {C : P.Cabinet} {μ : P.Mask} {x : State W} {d : ℝ} {n : ℕ}

/-- Depth zero automatic from seed supplies. -/
theorem zero (h : C.Height 0) (x : State W) (deep : (P.s.T : ℝ)^300 ≤ d) :
    Tower C (.basic _) x d where
  nn := by (set_option backward.isDefEq.respectTransparency false in
            have q2 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
            have q3 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q2
            have q4 := Grains.Proof.lower _ _ _ q3 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
            have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
            have q6 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
            have q7 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
            have q8 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q5 q6) (Grains.Proof.head _ _ _ _ q7)
            have q9 := Grains.Proof.lower _ _ _ q8 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q7))
            have q10 := Grains.Proof.pre_pos _ 300 _ q9 Grains.Proof.eps_pos
            let q11 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
            have q12 := @RankCircuits.Cash.Proof.epsL ℝ q11 RankCircuits.Cash.Proof.eps
            let q13 : ℝ := Nat.cast (Scale.T P.s)
            have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q13 _ _ _ 1 1 q12) rfl
            have q15 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q14
            have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q13 _ _ _ 2 2 q12) rfl
            have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q15 q16
            have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q13 _ _ _ 4 4 q12) rfl
            have q19 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q17 q18
            have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q13 _ _ _ 8 1 q12) rfl
            have q21 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q19 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q13) q20
            have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q13 _ _ _ 9 9 q12) rfl
            have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q21 q22
            have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q13 _ _ _ 18 18 q12) rfl
            have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
            have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q13 _ _ _ 36 1 q12) rfl
            have q27 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q25 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q13) q26
            have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q13 _ _ _ 37 37 q12) rfl
            have q29 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q27 q28
            have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q13 _ _ _ 74 1 q12) rfl
            have q31 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q29 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q13) q30
            have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q13 _ _ _ 75 75 q12) rfl
            have q33 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q31 q32
            have q34 := RankCircuits.Cash.Proof.preB q13 _ _ _ 150 150 q12
            have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
            have q36 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q33 q35
            have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 (RankCircuits.Cash.Proof.pre q13 300 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
            have q38 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 d) (RankCircuits.Cash.Proof.normNeg _ _ _ q36 q37) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
            have q39 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q38 deep
            have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
            have q41 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 d) q40
            have q42 := @RankCircuits.Cash.Proof.azl ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps))
            have q43 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q11) q41 q42
            have q46 := @RankCircuits.Cash.Proof.epsR ℝ q11 (RankCircuits.Cash.Proof.pre q13 300 RankCircuits.Cash.Proof.eps)
            have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q46 rfl
            have q49 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
            have q50 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
            have q52 := fun (q1 : ¬0 ≤ d) => have q44 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q43 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q45 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q39 q44
              (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q40 (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q48 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q10 rfl) q45 q47 :);
              have q51 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q48 q49 q50 :); (RankCircuits.Cash.Proof.hfalse q51 :)
            exact Classical.byContradiction q52)
  below _ := Ready.of_cert deep (fun f hf => by
    have a : f.depth ≤ 0 := h hf
    unfold Catalog.Fork.depth at a
    omega)

/-- Add one depth of realizations while shrinking radius. Run a round for all
fork tasks (even shallower ones), then splice in assignments at the new depth.
All inputs are shallower, so still represented as at minting. -/
theorem layer (t : Tower (C.trim n) μ x d) (height : C.Height (n+1))
    (low : x.pot + d ≤ (P.s.R : ℝ)^100)
    (u : ℕ) (big : P.s.T^300 ≤ u) (room : u * (P.s.F : ℝ)^5 ≤ d) :
    ∃ z, x.Below (d/2) z ∧ ∃ ν, Tower C ν z u := by
  have feed (q) (m : q ∈ C.tasks) : Feed (C.trim n) q.1 := by
    have hf := Cabinet.task_mem.mp m
    exact hf.feed (height hf)
  obtain ⟨z,b,made⟩ := t.round C.tasks (by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 := Finset.card (Cabinet.tasks C)
                                            let q3 := Scale.T P.s
                                            let q4 := q3 ^ 4
                                            let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                            let q6 : ℝ := Nat.cast q2
                                            have q7 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                                            let q8 : ℝ := Nat.cast q3
                                            have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 1 1 q7) rfl
                                            have q10 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q9
                                            have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 2 2 q7) rfl
                                            have q12 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q10 q11
                                            have q13 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q5 q3 4) q12
                                            have q14 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q13 (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                            have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            let q16 := RankCircuits.Cash.Proof.pre q8 4 RankCircuits.Cash.Proof.eps
                                            have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q18 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                                            have q19 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q15 q17 q18
                                            have q20 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q4) RankCircuits.Cash.Proof.eps) _ _ q14 q19
                                            have q21 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) q20 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                            have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 2 1 q7) rfl
                                            have q24 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q10 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q8) q23
                                            have q25 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q5 q3 3) q24
                                            have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q27 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) q26
                                            let q28 := RankCircuits.Cash.Proof.pre q8 3 RankCircuits.Cash.Proof.eps
                                            have q29 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps))
                                            have q30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q25 q27 q29
                                            have q31 := @RankCircuits.Cash.Proof.sendCmp ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q2 (q3 ^ 3) (@Cabinet.task_card P C)
                                            have q33 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                            have q34 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q33
                                            have q35 := Grains.Proof.lower _ _ _ q34 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                            have q36 := Grains.Proof.lower _ _ _ q35 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                            have q37 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                            have q38 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                            have q39 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q36 q37) (Grains.Proof.head _ _ _ _ q38)
                                            have q40 := Grains.Proof.step _ _ _ q39 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail _ _ 64 _ q38)) 3 4 _ 1 _ _ (Grains.Proof.nil q8) rfl
                                            have q41 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q36 q37) (Grains.Proof.head _ _ _ _ q38) 0 0 _ 1000000 q28 q16 q40 rfl
                                            have q42 := Grains.Proof.step _ _ _ q36 q37 0 0 _ 64000000 q28 q16 q41 rfl
                                            have q43 := Grains.Proof.step _ _ _ q35 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                              (Scale.grain P.s))))) 0 0 _ 2048000000 q28 q16 q42 rfl
                                            have q44 := Grains.Proof.step _ _ _ q34 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65536000000 q28 q16 q43 rfl
                                            have q45 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 65536000000 q28 q16 q44 rfl
                                            let q46 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q16
                                            have q47 := Grains.Proof.repay 1000000 65536000000 13 q28 q16 (RankCircuits.Cash.Proof.node q46 (RankCircuits.Cash.Proof.leaf
                                              ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q28)) (Grains.Proof.b_one 1000000 rfl) q45 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                            have q48 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                            have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                              (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q16) rfl
                                            have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                              (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q28) rfl
                                            let q51 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q28
                                            have q52 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q16) q51
                                            have q53 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q49 q50 q52
                                            have q54 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q47 q48 q53
                                            have q55 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                            have q56 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q54 q55 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q51 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                              (@RankCircuits.Cash.Proof.aj ℝ _ _ q51))
                                            have q57 := Grains.Proof.lower _ _ _ q39 (@Grains.Proof.head _ q8 1000000 _ (@Grains.Proof.tail _ _ 64 _ q38))
                                            have q58 := Grains.Proof.pre_pos _ 4 _ q57 Grains.Proof.eps_pos
                                            have q59 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q58 rfl
                                            have q60 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q46
                                            have q61 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q16 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                              (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                            have q62 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q46) q51
                                            have q63 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q61 q60) q62
                                            have q64 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q56 q59 q63
                                            have q66 := fun (q1 : ¬q2 ≤ q4) => have q22 := (@RankCircuits.Cash.Proof.sendGap ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) q4 q2 rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                              have q32 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q21 q22) (RankCircuits.Cash.Proof.certify _ _ _ _ q30 q31)
                                              (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q26 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                              have q65 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q32 q64 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q51 _ _ _
                                              (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q46 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q16 _ _ rfl) q18)
                                              (@RankCircuits.Cash.Proof.cLeaf ℝ _ q28 _ _ rfl) q18) :); (RankCircuits.Cash.Proof.hfalse q65 :)
                                            exact Classical.byContradiction q66)) feed
    (fun _ m => Cabinet.task_mem.mpr (Cabinet.task_mem.mp m)) low u big room
  let g (q : P.Task) : P.Stamp :=
    if h : q ∈ C.tasks then (made q h).choose else μ.tag (q.1.child q.2)
  refine ⟨z,b,μ.splice (.fromTask g) n,Nat.cast_nonneg _,?_⟩
  intro v cv

  have r := (t.below ((b.trans cv).mono (by (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                             have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast u)
                                             have q5 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                             have q6 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q5
                                             let q7 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps
                                             let q8 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                             have q9 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 q6 (@RankCircuits.Cash.Proof.azr ℝ q3 q8)
                                             have q10 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q9 (@RankCircuits.Cash.Rules.natNonneg ℝ q3 u)
                                             have q11 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                             have q12 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q11
                                             have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                             have q14 := Grains.Proof.lower _ _ _ q13 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                             have q15 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                             have q16 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                             have q17 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q14 q15) (Grains.Proof.head _ _ _ _ q16)
                                             have q18 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q16))
                                             let q19 : ℝ := Nat.cast (Scale.F P.s)
                                             have q20 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q16))) 0 5 _ 5 _ _ (Grains.Proof.nil q19) rfl
                                             let q21 := RankCircuits.Cash.Proof.pre q19 5 RankCircuits.Cash.Proof.eps
                                             have q22 := Grains.Proof.step _ _ _ q17 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q16)) 0 0 _ 5000000 RankCircuits.Cash.Proof.eps q21 q20 rfl
                                             have q23 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q14 q15) (Grains.Proof.head _ _ _ _ q16) 0 0 _ 5000000000000 RankCircuits.Cash.Proof.eps q21 q22 rfl
                                             have q24 := Grains.Proof.step _ _ _ q14 q15 0 0 _ 320000000000000 RankCircuits.Cash.Proof.eps q21 q23 rfl
                                             have q25 := Grains.Proof.step _ _ _ q13 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                               (Scale.grain P.s))))) 0 0 _ 10240000000000000 RankCircuits.Cash.Proof.eps q21 q24 rfl
                                             have q26 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                               (Scale.grain P.s)))) 0 0 _ 327680000000000000 RankCircuits.Cash.Proof.eps q21 q25 rfl
                                             have q27 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _
                                               (@Scale.grain _))) 0 0 _ 327680000000000000 RankCircuits.Cash.Proof.eps q21 q26 rfl
                                             let q28 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21
                                             have q29 := Grains.Proof.repay 1000000 327680000000000000 13 RankCircuits.Cash.Proof.eps q21 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                               ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q28) (Grains.Proof.b_one 1000000 rfl) q27 rfl
                                               (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                             have q30 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                             have q31 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                             have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                               (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q31 rfl
                                             have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                               (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q21) rfl
                                             have q34 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                               ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q21)
                                             have q35 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q32 q33 q34
                                             have q36 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q29 q30 q35
                                             have q37 := Grains.Proof.lower _ _ _ q18 (@Grains.Proof.head _ q19 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q16)))
                                             have q38 := Grains.Proof.pre_pos _ 5 _ q37 Grains.Proof.eps_pos
                                             have q39 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q38 rfl
                                             have q40 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q21 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                               (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 1⟩) rfl
                                             have q41 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q21)
                                             have q42 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q36 q39 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q40 q41)
                                             have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q7) rfl
                                             have q44 := RankCircuits.Cash.Proof.preR q19 _ _ _ 5 (@RankCircuits.Cash.Proof.epsR ℝ q3 q7)
                                             have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q44 rfl
                                             let q46 := RankCircuits.Cash.Proof.pre q19 5 q7
                                             have q47 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q46)
                                             have q48 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q43 q45 q47
                                             have q49 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q10 q42 q48
                                             have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q19 _ _ _ 2 2 q31) rfl
                                             have q51 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q19 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q19 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q19))
                                               (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q19 _ _ _ 1 1 q31) rfl)) q50
                                             have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q19 _ _ _ 4 1 q31) rfl
                                             have q53 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q51 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q19) q52
                                             have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
                                             let q55 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q46
                                             have q56 := @RankCircuits.Cash.Proof.normMul ℝ _ (Nat.cast u) (q19 ^ 5) q8 q28 q55 q4 q53 q54
                                             have q57 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q58 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast u * q19 ^ 5) q55 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q46) q56 q57
                                             have q59 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 d) q58 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                             have q60 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q59 room
                                             have q61 := Grains.Proof.pos (⟨1, 0, 1⟩) _ Grains.Proof.eps_pos rfl
                                             have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q46) (@Eq.refl Bool true)
                                             let q63 := RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps
                                             have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q63) rfl
                                             have q65 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q46) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q63)
                                             have q66 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q62 q64 q65
                                             have q67 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q60 q61 q66
                                             have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q31 rfl
                                             have q69 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 2) q68
                                             have q70 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 d) q69 q64
                                             have q71 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 d 2) q70
                                             have q72 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q63) q8
                                             have q73 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q71 q4 q72
                                             have q74 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q75 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 d) q74
                                             have q76 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q63 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                                             have q77 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q63) q8
                                             have q78 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q73 q75 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q76 q77)
                                             have q82 := fun (q1 : ¬d / 2 + Nat.cast u ≤ d) => have q79 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q78 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                               have q80 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q67 q79 (@RankCircuits.Cash.Proof.right0 ℝ _ _ q8 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                                               (@RankCircuits.Cash.Proof.cLeaf ℝ _ q63 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q8)) :);
                                               have q81 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q49 q80 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q8 _ _ _
                                               (@RankCircuits.Cash.Proof.cLeaf ℝ _ q46 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q7 _ _ (@Eq.refl Bool true)) q5) :); (RankCircuits.Cash.Proof.hfalse q81 :)
                                             exact Classical.byContradiction q82)))).mono
    (show _ ≤ (u : ℝ) by (set_option backward.isDefEq.respectTransparency false in
                          let q2 : ℝ := Nat.cast (Scale.T P.s)
                          let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                          have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast u)
                          have q5 := @RankCircuits.Cash.Rules.castNatPow ℝ q3 (Scale.T P.s) 300
                          have q6 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                          have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q6) rfl
                          have q8 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q7
                          have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q6) rfl
                          have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 4 q6) rfl
                          have q11 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q8 q9) q10
                          have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 8 1 q6) rfl
                          have q13 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q11 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q12
                          have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 9 9 q6) rfl
                          have q15 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q13 q14
                          have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 18 18 q6) rfl
                          have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q15 q16
                          have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 36 1 q6) rfl
                          have q19 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q17 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q18
                          have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 37 37 q6) rfl
                          have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q19 q20
                          have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 74 1 q6) rfl
                          have q23 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q21 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q22
                          have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 75 75 q6) rfl
                          have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
                          have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 150 150 q6) rfl
                          have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q25 q26
                          have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre q2 300 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q29 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q5 q27) q28
                          have q30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 q29 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                          have q31 := @RankCircuits.Cash.Proof.sendCmp ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Scale.T P.s ^ 300) u big
                          have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q33 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q27 (RankCircuits.Cash.Proof.normNeg _ _ _ q4 q32) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q36 := fun (q1 : ¬q2 ^ 300 ≤ Nat.cast u) => have q34 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q33 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                            have q35 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q30 q31) q34 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q32
                            (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q35 :)
                          exact Classical.byContradiction q36)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                     have q3 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast u)
                                                                     have q4 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                                                     have q5 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q4
                                                                     let q6 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps
                                                                     have q7 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                                                                     have q8 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q3 q5 q7
                                                                     have q9 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q8 (@RankCircuits.Cash.Rules.natNonneg ℝ q2 u)
                                                                     have q10 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                     have q11 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q10
                                                                     have q12 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                     have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                       (Scale.grain P.s)))))
                                                                     have q14 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                     have q15 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                     have q16 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.head _ _ _ _ q15)
                                                                     have q17 := Grains.Proof.lower _ _ _ q16 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q15))
                                                                     let q18 : ℝ := Nat.cast (Scale.F P.s)
                                                                     have q19 := Grains.Proof.step _ _ _ q17 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q15))) 0 5 _ 5 _ _
                                                                       (Grains.Proof.nil q18) rfl
                                                                     let q20 := RankCircuits.Cash.Proof.pre q18 5 RankCircuits.Cash.Proof.eps
                                                                     have q21 := Grains.Proof.step _ _ _ q16 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q15)) 0 0 _ 5000000 RankCircuits.Cash.Proof.eps q20 q19 rfl
                                                                     have q22 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.head _ _ _ _ q15) 0 0 _ 5000000000000 RankCircuits.Cash.Proof.eps q20 q21 rfl
                                                                     have q23 := Grains.Proof.step _ _ _ q13 q14 0 0 _ 320000000000000 RankCircuits.Cash.Proof.eps q20 q22 rfl
                                                                     have q24 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                       (Scale.grain P.s))))) 0 0 _ 10240000000000000 RankCircuits.Cash.Proof.eps q20 q23 rfl
                                                                     have q25 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                       (Scale.grain P.s)))) 0 0 _ 327680000000000000 RankCircuits.Cash.Proof.eps q20 q24 rfl
                                                                     have q26 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _
                                                                       (@Scale.grain _))) 0 0 _ 327680000000000000 RankCircuits.Cash.Proof.eps q20 q25 rfl
                                                                     let q27 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q20
                                                                     have q28 := Grains.Proof.repay 1000000 327680000000000000 13 RankCircuits.Cash.Proof.eps q20 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                       ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q27) (Grains.Proof.b_one 1000000 rfl) q26 rfl
                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                     have q29 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                                     have q30 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                                                     have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q30 rfl
                                                                     have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q20) rfl
                                                                     have q33 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                                       ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q20)
                                                                     have q34 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q31 q32 q33
                                                                     have q35 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q28 q29 q34
                                                                     have q36 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head _ q18 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q15)))
                                                                     have q37 := Grains.Proof.pre_pos _ 5 _ q36 Grains.Proof.eps_pos
                                                                     have q38 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q37 rfl
                                                                     have q39 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q27
                                                                     have q40 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q20 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                       (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                       (⟨1, 0, 0⟩) rfl
                                                                     have q41 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q35 q38 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q40 q39)
                                                                     have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q6) rfl
                                                                     have q43 := RankCircuits.Cash.Proof.preR q18 _ _ _ 5 (@RankCircuits.Cash.Proof.epsR ℝ q2 q6)
                                                                     have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
                                                                     let q45 := RankCircuits.Cash.Proof.pre q18 5 q6
                                                                     have q46 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q45)
                                                                     have q47 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q42 q44 q46
                                                                     have q48 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q9 q41 q47
                                                                     have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q18 _ _ _ 2 2 q30) rfl
                                                                     have q50 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q18 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q18 _
                                                                       (@RankCircuits.Cash.Proof.normAtom ℝ _ q18)) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q18 _ _ _ 1 1 q30) rfl)) q49
                                                                     have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q18 _ _ _ 4 1 q30) rfl
                                                                     have q52 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q50 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q18) q51
                                                                     have q53 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q3 q52 q44
                                                                     have q54 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q55 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast u * q18 ^ 5) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q45) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q45) q53 q54
                                                                     have q56 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 d) q55 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                     have q57 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q56 room
                                                                     have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q59 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 d) q58
                                                                     have q60 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                       (RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps))
                                                                     have q61 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q3 q59 q60
                                                                     have q65 := fun (q1 : ¬Nat.cast u ≤ d) => have q62 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q61
                                                                       (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q63 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q57 q62 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
                                                                       (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q58 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                       have q64 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q48 q63
                                                                       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q54 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q6 _ _ rfl) q4) :); (RankCircuits.Cash.Proof.hfalse q64 :)
                                                                     exact Classical.byContradiction q65))
  refine r.splice height (fun f hf i => ?_)
  have m := (Cabinet.task_mem (b := i)).mpr hf
  change Certified μ f i v u (g (f,i))
  simpa only [g,dif_pos m] using (made (f,i) m).choose_spec v cv

end Tower

end OAI.NumberTheory.EllipticRank.Inv.Palette
