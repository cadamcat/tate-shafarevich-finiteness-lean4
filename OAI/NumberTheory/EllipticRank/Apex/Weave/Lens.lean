-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.Weave.Glass
public import OAI.NumberTheory.EllipticRank.Apex.Weave.Stencil
public import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {C : Frame S} {U V W : Set C.M}

variable {F : Fleet} {G I : Type} [Fintype I]

variable {J : Stencil C F G} {L : Desk C I G}

/-- Subdivision of slot (`Fine`) and output (`Zoom`) windows. -/
structure Lens (J : Stencil C F G) where
  x : (s : F.Slot) → Glass (J.D s)
  z : (j : F.Entry) → Glass (J.Z j)

namespace Lens
variable (N : Lens J)

abbrev Fine := (s : F.Slot) × (N.x s).I
abbrev Zoom := (j : F.Entry) × (N.z j).I
abbrev span (f : N.Fine) := (N.x f.1).cell f.2
abbrev pan (z : N.Zoom) := (N.z z.1).cell z.2

def Hits (z : N.Zoom) (s t : N.Fine) :=
  ¬Disjoint (N.span s + N.span t) (N.pan z)

/-- Addressing back to the old symbol windows. -/
structure Route (L : Desk C I G) where
  index : N.Fine → I
  tag (s) : J.tag s.1 = L.tag (index s)
  room (s) : N.span s ⊆ L.U (index s)

/-- Approximate degeneration scores, constant per piece and with off-term
gap d (less the error). -/
structure Focus (d δ : ℝ) where
  a : N.Fine → ℝ
  b : N.Zoom → ℝ
  lo (s) : d ≤ a s
  equal : ∀ z s t, N.Hits z s t → Fleet.kept z.1 s.1 t.1 →
    |a s + a t - b z| ≤ δ
  high : ∀ z s t, N.Hits z s t → J.has z.1 s.1 t.1 → ¬Fleet.kept z.1 s.1 t.1 →
    b z + d - δ ≤ a s + a t

omit [Fintype I] in
/-- Choose subdivisions, address slot pieces to old windows, sample scores. -/
lemma refine_score (good : J.Good) (fit : J.Fits L) {δ : ℝ} (dp : 0 < δ) :
    ∃ N : Lens J, Nonempty (N.Route L) ∧ Nonempty (N.Focus L.d δ) := by
  obtain ⟨S⟩ := good.scores
  let a s p := L.d * S.a s p
  let b j p := L.d * S.b j p
  choose x small cover using fun s => Glass.focus (J.slot s) (good.compact_slot s)
    (s := a s) (continuousOn_const.mul (S.cont_slot s)) (show 0 < δ/3 by positivity)
    (fun i : {i : I // J.tag s = L.tag i} => (L.win i.1).cell.isOpen) (fun p hp =>
      mem_iUnion.mpr (let ⟨i,h,e⟩ := fit.cover s p hp; ⟨⟨i,h⟩,e⟩))
  choose z fine _ using fun j => Glass.focus (J.out j) (good.compact_out j)
    (s := b j) (continuousOn_const.mul (S.cont_out j)) (show 0 < δ/3 by positivity)
    (fun _ : Unit => isOpen_univ) (fun _ _ => mem_iUnion.mpr ⟨(),trivial⟩)
  let N : Lens J := ⟨x,z⟩
  choose idx room using cover
  refine ⟨N,⟨⟨fun s => (idx s.1 s.2).1,fun s => (idx s.1 s.2).2,fun s => room s.1 s.2⟩⟩,?_⟩
  let m (s : N.Fine) := a s.1 ((x s.1).pt s.2)
  let n (j : N.Zoom) := b j.1 ((z j.1).pt j.2)
  obtain ⟨B,hB⟩ := (finite_range m).bddBelow
  have hit (j : N.Zoom) (s t : N.Fine) (h : N.Hits j s t) :
      ∃ p ∈ J.D s.1, ∃ r ∈ J.D t.1, p+r ∈ J.Z j.1 ∧
        |a s.1 p - m s| ≤ δ/3 ∧ |a t.1 r - m t| ≤ δ/3 ∧
        |b j.1 (p+r) - n j| ≤ δ/3 := by
    obtain ⟨_,⟨_,hp,_,hr,rfl⟩,hz⟩ := not_disjoint_iff.mp h
    exact ⟨_,(x s.1).sub s.2 hp,_,(x t.1).sub t.2 hr,
      (z j.1).sub j.2 hz,small _ _ _ hp,small _ _ _ hr,fine _ _ _ hz⟩
  refine ⟨⟨fun s => m s + (L.d-B),fun j => n j + 2*(L.d-B),
    fun s => by linarith only [show B ≤ m s from hB ⟨s,rfl⟩],?_,?_⟩⟩
  · intro j s t h kept
    obtain ⟨p,hp,r,hr,-,_,_,_⟩ := hit j s t h
    have : a s.1 p + a t.1 r = b j.1 (p+r) := by
      unfold a b
      rw [←mul_add,S.agree _ _ _ kept _ hp _ hr]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ qi2 qi3 qi4
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := m s + (L.d - B) + (m t + (L.d - B)) - (n j + 2 * (L.d - B))
     let q4 := |q3|
     let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q7 := |q3|
     let q8 := Cash.Proof.pre B 1 Cash.Proof.eps
     have q9 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 B) q9
     let q11 := Cash.Proof.pre L.d 1 Cash.Proof.eps
     let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
     have q13 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) q12
     have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 L.d) q10 q13
     let q15 := Cash.Proof.pre (m s) 1 Cash.Proof.eps
     let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
     have q17 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.node q12 q16)
     have q18 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q16 q12) q17
     have q19 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (m s)) q14 q18
     have q20 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (m t)) q14 (@Cash.Proof.right0 ℝ _ _ q12 _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q12))
     have q21 := @Cash.Proof.aLeaf ℝ q6 q11 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     let q22 := Cash.Proof.leaf ⟨2, 0, 0⟩ q11
     let q23 := Cash.Proof.pre (m t) 1 Cash.Proof.eps
     let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
     have q25 := Cash.Proof.right0 _ _ _ _ _ q21 (@Cash.Proof.aj ℝ q6 q22 q24)
     have q26 := @Cash.Proof.aLeaf ℝ q6 q8 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     let q27 := Cash.Proof.leaf ⟨0, 2, 0⟩ q8
     have q28 := Cash.Proof.left0 _ _ _ _ _ q26 (@Cash.Proof.aj ℝ q6 q27 q16)
     have q29 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q22 q24) (Cash.Proof.node q27 q16)
     have q30 := Cash.Proof.normAdd _ _ _ _ _ q19 q20 (Cash.Proof.both _ _ _ _ _ _ _ q25 q28 q29)
     have q31 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q11) rfl
     have q32 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q6 q8) rfl
     have q33 := Cash.Proof.mulR _ _ _ _ _ _ q31 q32 (@Cash.Proof.aj ℝ q6 q22 q27)
     have q34 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) q14 q33
     have q35 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (n j)) q34 (@Cash.Proof.right1 ℝ _ q22 q27 _ _ _ (@Cash.Proof.ajs ℝ _ _ q27) (@Cash.Proof.aj ℝ _ q22 _))
     have q36 := @Cash.Proof.cLeaf ℝ q6 q11 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q37 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q38 := Cash.Proof.pre (n j) 1 Cash.Proof.eps
     have q39 := @Cash.Proof.cLeaf ℝ q6 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q40 := Cash.Proof.both _ _ _ _ _ _ _ q37 q39 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q41 := Cash.Proof.both _ _ _ _ _ _ _ q36 q40 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q42 := Cash.Proof.left0 _ _ _ _ _ q36 (@Cash.Proof.azl ℝ q6 q24)
     have q43 := Cash.Proof.left0 _ _ _ _ _ q37 (@Cash.Proof.azl ℝ q6 q16)
     let q44 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
     have q45 := Cash.Proof.right0 _ _ _ _ _ q43 (@Cash.Proof.aj ℝ q6 q16 q44)
     let q46 := Cash.Proof.node q16 q44
     have q47 := Cash.Proof.both _ _ _ _ _ _ _ q42 q45 (@Cash.Proof.aj ℝ q6 q24 q46)
     have q48 := Cash.Proof.normSub _ _ _ _ _ q30 (Cash.Proof.normNeg _ _ _ q35 q41) q47
     let q49 := Cash.Proof.pre q4 1 Cash.Proof.eps
     have q50 := @Cash.Proof.cLeaf ℝ q6 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q50
     let q52 := Cash.Proof.leaf ⟨0, 1, 0⟩ q49
     let q53 := Cash.Proof.node q52 q24
     have q54 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q24 q52) (@Cash.Proof.aj ℝ q6 q53 q46)
     have q56 := fun (q5 : q7 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q48 q51 q54) q5
     have q58 := @Cash.Proof.cLeaf ℝ q6 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q59 := @Cash.Proof.cLeaf ℝ q6 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q60 := @Cash.Proof.cLeaf ℝ q6 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q61 := Cash.Proof.both _ _ _ _ _ _ _ q59 q60 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q62 := Cash.Proof.both _ _ _ _ _ _ _ q58 q61 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q63 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q48 q62) q51 (@Cash.Proof.left0 ℝ _ _ _ q52 _ _ (@Cash.Proof.ajs ℝ _ _ q52) (@Cash.Proof.aj ℝ _ _ _))
     have q65 := fun (q57 : q7 = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q63 q57
     have q66 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q3))
     have q68 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
     have q69 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
     have q70 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 3) q69
     let q71 := Cash.Proof.pre δ 1 Cash.Proof.eps
     have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ q6 q71) rfl
     have q73 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 δ) q70 q72
     let q74 := a s.fst p - m s
     let q75 := Cash.Proof.pre |q74| 1 Cash.Proof.eps
     have q76 := @Cash.Proof.cLeaf ℝ q6 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q77 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (|q74|)) q76
     let q78 := Cash.Proof.leaf ⟨1, 0, 2⟩ q71
     have q79 := @Cash.Proof.ajs ℝ q6 q78 (Cash.Proof.leaf ⟨0, 1, 0⟩ q75)
     have q80 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 δ 3) q73) q77 q79
     have q81 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q80 qi2
     let q82 := |a t.fst r - m t|
     have q83 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (m t)) q58
     have q84 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (a t.fst r)) q83 (@Cash.Proof.ajs ℝ _ _ _)
     have q85 := @Cash.Proof.cLeaf ℝ q6 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q86 := Cash.Proof.pre (a t.fst r) 1 Cash.Proof.eps
     have q87 := @Cash.Proof.cLeaf ℝ q6 q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q88 := Cash.Proof.both _ _ _ _ _ _ _ q85 q87 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q89 := @Cash.Proof.cLeaf ℝ q6 q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q90 := Cash.Proof.both _ _ _ _ _ _ _ q58 q89 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q91 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q84 q88) q90
     have q92 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q82) q91 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q93 := And.right (@Cash.Rules.abs_rule ℝ q6 (a t.fst r - m t))
     have q94 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q92 (And.left (And.right q93))
     have q95 := @Cash.Proof.cLeaf ℝ q6 q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q96 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 δ) q95
     have q97 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q96 (@Cash.Proof.aj ℝ _ _ _)
     have q100 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q82 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q101 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q82) q100
     let q102 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q82 1 Cash.Proof.eps)
     have q103 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 δ 3) q73) q101 (@Cash.Proof.ajs ℝ q6 q78 q102)
     have q104 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q103 qi3
     let q105 := b j.fst (p + r)
     let q106 := q105 - n j
     let q107 := Cash.Proof.pre |q106| 1 Cash.Proof.eps
     have q108 := @Cash.Proof.cLeaf ℝ q6 q107 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q109 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (|q106|)) q108
     let q110 := Cash.Proof.leaf ⟨0, 1, 0⟩ q107
     have q111 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 δ 3) q73) q109 (@Cash.Proof.ajs ℝ q6 q78 q110)
     have q112 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q111 qi4
     have q113 := @Cash.Proof.aLeaf ℝ q6 q71 (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (⟨2, 0, 2⟩) rfl
     let q114 := Cash.Proof.leaf ⟨2, 0, 2⟩ q71
     have q115 := @Cash.Proof.left1 ℝ _ q102 q78 q78 q114 (Cash.Proof.node q102 q114) q113 (@Cash.Proof.aj ℝ q6 q102 q114)
     have q116 := @Cash.Proof.aj ℝ q6 q110 (Cash.Proof.node q102 q114)
     have q117 := Cash.Proof.hadd _ _ _ _ _ q104 q112 (Cash.Proof.right1 _ _ _ _ _ q115 q116)
     have q118 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (m s)) q59
     have q119 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (a s.fst p)) q118 (@Cash.Proof.aj ℝ _ _ _)
     let q120 := Cash.Proof.pre (a s.fst p) 1 Cash.Proof.eps
     have q121 := @Cash.Proof.cLeaf ℝ q6 q120 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q122 := @Cash.Proof.cLeaf ℝ q6 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q123 := Cash.Proof.both _ _ _ _ _ _ _ q121 q122 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q124 := @Cash.Proof.cLeaf ℝ q6 q120 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q125 := Cash.Proof.both _ _ _ _ _ _ _ q124 q59 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q126 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q119 q123) q125
     have q127 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (|q74|)) q126 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q128 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q74))
     have q129 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q127 (And.left q128)
     have q130 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q105) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (a s.fst p)) (@Cash.Proof.normAtom ℝ q6 (a t.fst r))
       (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q121 q87 (@Cash.Proof.azl ℝ q6 Cash.Proof.z))) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q131 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q130 this
     have q132 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (n j)) q39
     have q133 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q105) q132 (@Cash.Proof.aj ℝ _ _ q44)
     let q134 := Cash.Proof.pre q105 1 Cash.Proof.eps
     have q135 := @Cash.Proof.cLeaf ℝ q6 q134 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q136 := Cash.Proof.both _ _ _ _ _ _ _ q135 q60 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     let q137 := Cash.Proof.leaf ⟨1, 0, 0⟩ q107
     let q138 := Cash.Proof.leaf ⟨0, 1, 0⟩ q134
     let q139 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
     have q140 := @Cash.Proof.aj ℝ q6 q137 (Cash.Proof.node q138 q139)
     have q141 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (|q106|)) (Cash.Proof.normNeg _ _ _ q133 q136) q140
     have q142 := And.left (And.right (@Cash.Rules.abs_rule ℝ q6 q106))
     have q143 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q141 q142
     have q144 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q120) q137
     let q145 := Cash.Proof.leaf ⟨0, 1, 0⟩ q86
     have q146 := Cash.Proof.left1 _ _ _ _ _ q135 (@Cash.Proof.azr ℝ q6 q145)
     have q147 := Cash.Proof.right0 _ _ _ _ _ q146 (@Cash.Proof.aj ℝ q6 q145 q139)
     have q148 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q120) q137) (Cash.Proof.node q145 q139)
     have q149 := Cash.Proof.hadd _ _ _ _ _ q131 q143 (Cash.Proof.both _ _ _ _ _ _ _ q144 q147 q148)
     let q151 := Cash.Proof.node q137 q53
     have q152 := Cash.Proof.right0 _ _ _ _ _ q121 (@Cash.Proof.azl ℝ q6 q151)
     let q153 := Cash.Proof.leaf ⟨1, 0, 0⟩ q75
     have q154 := Cash.Proof.left1 _ _ _ _ _ q122 (@Cash.Proof.azr ℝ q6 q153)
     have q155 := Cash.Proof.right0 _ _ _ _ _ q154 (@Cash.Proof.aj ℝ q6 q153 q145)
     have q156 := @Cash.Proof.aj ℝ q6 q151 (Cash.Proof.node q153 q145)
     have q158 := @Cash.Proof.cLeaf ℝ q6 q107 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q159 := @Cash.Proof.right0 ℝ _ q137 q53 q110 Cash.Proof.z q53 q158 (@Cash.Proof.azl ℝ q6 q53)
     let q160 := Cash.Proof.node q114 q145
     have q161 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q114 q145) (@Cash.Proof.aj ℝ q6 q102 q160)
     let q162 := Cash.Proof.node q102 q160
     have q163 := Cash.Proof.right1 _ _ _ _ _ q161 (@Cash.Proof.aj ℝ q6 q153 q162)
     have q164 := @Cash.Proof.aj ℝ q6 q53 (Cash.Proof.node q153 q162)
     let q166 := Cash.Proof.leaf ⟨0, 1, 2⟩ q71
     have q167 := @Cash.Proof.aLeaf ℝ q6 q71 (⟨0, 1, 0⟩) (⟨2, 0, 2⟩) (⟨0, 1, 2⟩) rfl
     have q168 := Cash.Proof.both _ _ _ _ _ _ _ q167 q87 (@Cash.Proof.azr ℝ q6 q166)
     have q169 := Cash.Proof.both _ _ _ _ _ _ _ q100 q168 (@Cash.Proof.azl ℝ q6 q166)
     have q170 := Cash.Proof.right1 _ _ _ _ _ q169 (@Cash.Proof.aj ℝ q6 q153 q166)
     have q171 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ q52 q24 _ _ _ q50 q85 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q170 (@Cash.Proof.azl ℝ _ _)
     let q176 := Cash.Proof.node q52 (Cash.Proof.leaf ⟨0, 1, 0⟩ q23)
     have q177 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q82 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q82) (Cash.Proof.normNeg _ _ _ q84 q88) (@Cash.Proof.right1 ℝ _ q24 q145 _ _ _ (@Cash.Proof.aj ℝ _ _ q145)
       (@Cash.Proof.aj ℝ _ q24 _))) (And.left q93)
     have q179 := And.left (And.right (@Cash.Rules.abs_rule ℝ q6 q74))
     have q180 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q74 q153 _ _ (@Cash.Proof.normAtom ℝ q6 (|q74|)) (Cash.Proof.normNeg _ _ _ q119 q123) (@Cash.Proof.right1 ℝ _ _ q16 q153 _ _
       (@Cash.Proof.aj ℝ _ q153 q16) (@Cash.Proof.aj ℝ _ _ _))) q179
     have q181 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q120) rfl
     have q182 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q86) rfl
     have q183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q134) rfl
     have q184 := Cash.Proof.mulL _ _ _ _ _ _ q182 q183 (@Cash.Proof.aj ℝ _ _ q138)
     let q185 := Cash.Proof.leaf ⟨1, 0, 0⟩ q120
     let q186 := Cash.Proof.leaf ⟨1, 0, 0⟩ q86
     have q187 := @Cash.Proof.aj ℝ q6 q185 (Cash.Proof.node q186 q138)
     have q188 := Cash.Proof.heqMul _ _ _ q131 (Cash.Proof.mulL _ _ _ _ _ _ q181 q184 q187)
     have q189 := @Cash.Proof.cLeaf ℝ q6 q134 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q190 := Cash.Proof.both _ _ _ _ _ _ _ q189 q39 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q191 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q133 q136) q190
     have q192 := @Cash.Proof.aj ℝ q6 q137 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q134) q44)
     have q193 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (|q106|)) q191 q192
     have q194 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q106))
     have q195 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q193 (And.left q194)
     have q196 := @Cash.Proof.left1 ℝ _ q186 q138 (Cash.Proof.leaf ⟨1, 0, 0⟩ q134) Cash.Proof.z q186 q189 (@Cash.Proof.azr ℝ q6 q186)
     have q197 := Cash.Proof.right0 _ _ _ _ _ q196 (@Cash.Proof.aj ℝ q6 q186 q44)
     have q198 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q185 q137) (Cash.Proof.node q186 q44)
     have q199 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q185 q137) q197 q198
     have q202 := @Cash.Proof.right0 ℝ _ q137 q176 q110 Cash.Proof.z q176 q158 (@Cash.Proof.azl ℝ q6 q176)
     let q203 := Cash.Proof.node q114 q186
     have q204 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q114 q186) (@Cash.Proof.aj ℝ q6 q102 q203)
     let q205 := Cash.Proof.node q102 q203
     have q206 := Cash.Proof.right1 _ _ _ _ _ q204 (@Cash.Proof.aj ℝ q6 q153 q205)
     have q207 := @Cash.Proof.aj ℝ q6 q176 (Cash.Proof.node q153 q205)
     have q209 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ q24 q52 _ _ _ _ q50 q58 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.right1 ℝ _ q153 q205 _ q166 _ (@Cash.Proof.both ℝ _ _ _ q102 q203 _ q166 q166 q100
       (@Cash.Proof.both ℝ _ _ q145 q114 q186 q166 _ q166 q167 q89 (@Cash.Proof.azr ℝ q6 q166)) (@Cash.Proof.azl ℝ q6 q166)) (@Cash.Proof.aj ℝ q6 q153 q166)) (@Cash.Proof.azl ℝ _ _)
     have q214 := fun (q1 : ¬q4 ≤ δ) => have q98 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q97 (Cash.Proof.negLE _ _ _ q1) :); have q99 := (Cash.Proof.hadd _ _ _ _ _ q94 q98 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
       (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q174 := (fun (q67 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q53 q46)) =>
       have q150 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q149 q67 (@Cash.Proof.both ℝ _ _ _ q53 q46 _ _ _ (@Cash.Proof.left1 ℝ _ _ q137 q53 _ _ (@Cash.Proof.aj ℝ _ q137 q53) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.right1 ℝ _ q16 q44 _ q145 _ (@Cash.Proof.left1 ℝ _ q145 q139 q44 _ q145 q39 (@Cash.Proof.azr ℝ q6 q145)) (@Cash.Proof.aj ℝ _ q16 q145)) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q157 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q129 q150 (Cash.Proof.both _ _ _ _ _ _ _ q152 q155 q156) :); have q165 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q117 q157
       (Cash.Proof.both _ _ _ _ _ _ _ q159 q163 q164) :); have q172 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q99 q165 q171 :); have q173 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q81 q172
       (@Cash.Proof.both ℝ _ _ q78 q153 q166 _ _ _ (@Cash.Proof.cLeaf ℝ _ q75 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q71 _ _ rfl) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q173 :) :);
       have q178 := (Cash.Proof.hadd _ _ _ _ _ q177 q98 (@Cash.Proof.both ℝ _ q24 _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q24 _) (@Cash.Proof.left1 ℝ _ _ q145 _ _ _ (@Cash.Proof.ajs ℝ _ q145 _) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.aj ℝ _ _ _)) :); have q212 := (fun (q175 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q176 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) q139))) => have q200 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
       (Cash.Proof.hadd _ _ _ _ _ q188 q195 q199) q175 (@Cash.Proof.both ℝ _ _ _ q176 _ _ _ _ (@Cash.Proof.left1 ℝ _ q185 q137 q176 _ _ (@Cash.Proof.aj ℝ _ q137 q176) (@Cash.Proof.aj ℝ _ q185 _)) (@Cash.Proof.right1 ℝ _ _ q139 _ q186 _
       (@Cash.Proof.left1 ℝ _ q186 q44 q139 _ q186 q60 (@Cash.Proof.azr ℝ q6 q186)) (@Cash.Proof.aj ℝ _ _ q186)) (@Cash.Proof.aj ℝ _ _ _)) :); have q201 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q180 q200
       (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q185 _ _ _ _ q124 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.right0 ℝ _ _ q186 _ q153 _ (@Cash.Proof.left1 ℝ _ q153 q16 _ _ q153 q59 (@Cash.Proof.azr ℝ q6 q153))
       (@Cash.Proof.aj ℝ _ q153 q186)) (@Cash.Proof.aj ℝ _ _ _)) :); have q208 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q117 q201 (Cash.Proof.both _ _ _ _ _ _ _ q202 q206 q207) :);
       have q210 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q178 q208 q209 :); have q211 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q81 q210 (@Cash.Proof.both ℝ _ _ q78 q153 q166 _ _ _
       (@Cash.Proof.cLeaf ℝ _ q75 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q71 _ _ rfl) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q211 :) :); (Or.elim (Or.imp q56 q65 (And.right q66)) q174 q212 :)
     exact Classical.byContradiction q214)
  · intro j s t h has off
    obtain ⟨p,hp,r,hr,hz,_,_,_⟩ := hit j s t h
    have : b j.1 (p+r) + L.d ≤ a s.1 p + a t.1 r := by
      simpa [a,b,mul_add] using mul_le_mul_of_nonneg_left
        (S.gap _ _ _ has off _ hp _ hr hz) fit.pos.le
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ qi2 qi3 qi4
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q3 := @Cash.Rules.abs_rule ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (b j.fst (p + r) - n j)
     have q6 := @Cash.Rules.abs_rule ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (a t.fst r - m t)
     have q8 := @Cash.Rules.abs_rule ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (a s.fst p - m s)
     have q11 := fun (q1 : ¬n j + 2 * (L.d - B) + L.d - δ ≤ m s + (L.d - B) + (m t + (L.d - B))) => have q4 : ((-(b j.fst (p + r) - n j)) : ℝ) ≤ (|b j.fst (p + r) - n j|) := ((And.left (And.right (And.right q3))) :);
       have q5 : ((m s + (L.d - B) + (m t + (L.d - B))) : ℝ) < (n j + 2 * (L.d - B) + L.d - δ) := ((not_le.mp q1) :); have q7 : ((a t.fst r - m t) : ℝ) ≤ (|a t.fst r - m t|) := ((And.left (And.right q6)) :);
       have q9 : ((a s.fst p - m s) : ℝ) ≤ (|a s.fst p - m s|) := ((And.left (And.right q8)) :); (lt_irrefl _ (by linear_combination qi2 + q4 + q5 + qi4 + q7 + this + q9 + qi3 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q11)
end Lens
end OAI.NumberTheory.EllipticRank.Apex
