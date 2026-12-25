-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Music.Lift
public import OAI.NumberTheory.EllipticRank.XTR.Music.Echo

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Desk.Music
open OAI.NumberTheory.RankCircuits XTR HX HX.Obj
open NSA Growth ScaleSeq
set_option synthInstance.maxSize 4096

variable {p : Concert}
variable {G : Scale} [Big G] {k : HX.Sig G} {C : HX G k} {V : C.Obj}

/-- Test guarantee through (lower) precision. -/
def Plays (X : Sheet p V) :=
  ∀ b a g v w, permitted p.menu b g (play v) (play w) →
    (report X b a g v w / V.dim).val =ₐ[precision.v] ideal b a v w

set_option maxHeartbeats 4000000 in
theorem plays_of_fine {X : Sheet p V} (lx : Legal X)
    (pos : 0 < V.dim) (cost : fine X ≤ V.dim / 100) : Plays X := by
  intro b a g v w h
  have t : G.res price *
      |report X b a g v w / V.dim - G.res (ideal b a v w)| ≤ 2 := by
    have s : G.res price * |defect X b a g v w| ≤ 2 * V.dim := by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       let q2 := |defect X b a g v w|
       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q4 := @Scale.instIsStrictOrderedRingR G
       let q5 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
       have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R G) q5) (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
       let q7 := Cash.Proof.pre (dim V) 1 Cash.Proof.eps
       have q8 := @Cash.Proof.azr (Scale.R G) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
       have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 (dim V)) q6 q8
       have q10 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 pos
       have q11 := @Cash.Proof.normAtom (Scale.R G) q5 (Scale.res G price)
       have q12 := @Cash.Proof.epsL (Scale.R G) q5 (Cash.Proof.pre q2 1 Cash.Proof.eps)
       have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Scale.res G price) _ _ _ 1 q12) (@Eq.refl Bool true)
       have q14 := Cash.Proof.normMul _ _ _ _ _ q11 (@Cash.Proof.normAtom (Scale.R G) q5 q2) q13
       have q15 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R G) q5 q7) rfl
       have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R G) q5 2) (@Cash.Proof.normAtom (Scale.R G) q5 (dim V)) q15
       have q17 := @Cash.Proof.cLeaf (Scale.R G) q5 q7 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q18 := Cash.Proof.normSub _ _ _ _ _ q14 (Cash.Proof.normNeg _ _ _ q16 q17) (@Cash.Proof.aj _ _ _ _)
       have q20 := @Cash.Proof.hpos (Scale.R G) q5 (⟨100, 0, 98⟩) rfl
       have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨100, 0, 98⟩) (⟨0, 200, 98⟩) (@Cash.Proof.epsR (Scale.R G) q5 q7) rfl
       let q22 := Cash.Proof.pre (Scale.res G price) 1 (Cash.Proof.pre q2 1 Cash.Proof.eps)
       have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 98⟩) (⟨100, 0, 98⟩) (@Cash.Proof.epsR (Scale.R G) q5 q22) (@Eq.refl Bool true)
       let q24 := Cash.Proof.leaf ⟨100, 0, 98⟩ q22
       have q25 := @Cash.Proof.aj (Scale.R G) q5 q24 (Cash.Proof.leaf ⟨0, 200, 98⟩ q7)
       have q27 := @Cash.Proof.cLeaf (Scale.R G) q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 (dim V)) q27
       have q29 := Cash.Proof.normSub _ _ _ _ _ q14 q28 (@Cash.Proof.aj _ _ _ _)
       have q30 := @Cash.Proof.cLeaf (Scale.R G) q5 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q31 := @Cash.Proof.cLeaf (Scale.R G) q5 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q32 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
       have q33 := @Cash.Proof.both (Scale.R G) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q22) q32 (Cash.Proof.leaf ⟨0, 1, 0⟩ q22) (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) Cash.Proof.z Cash.Proof.z Cash.Proof.z q30 q31 (@Cash.Proof.azl
         (Scale.R G) q5 Cash.Proof.z)
       have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 (fine X)) (Cash.Proof.normNeg _ _ _ q29 q33) (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
       have q35 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q34 (@allowed _ _ qi1 _ _ _ _ lx _ a _ _ _ h)
       have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 98⟩) (⟨0, 100, 98⟩) (@Cash.Proof.epsR (Scale.R G) q5 q22) rfl
       have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 98⟩) (⟨100, 0, 98⟩) (@Cash.Proof.epsR (Scale.R G) q5 q7) rfl
       let q38 := Cash.Proof.pre (fine X) 1 Cash.Proof.eps
       have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 98⟩) (⟨100, 0, 98⟩) (@Cash.Proof.epsR (Scale.R G) q5 q38) rfl
       have q40 := Cash.Proof.mulL _ _ _ _ _ _ q37 q39 (@Cash.Proof.aj _ _ _ _)
       let q41 := Cash.Proof.leaf ⟨0, 100, 98⟩ q22
       have q42 := @Cash.Proof.aj (Scale.R G) q5 q41 (Cash.Proof.node (Cash.Proof.leaf ⟨100, 0, 98⟩ q7) (Cash.Proof.leaf ⟨100, 0, 98⟩ q38))
       have q43 := Cash.Proof.hmul _ _ _ _ _ q35 q20 (Cash.Proof.mulL _ _ _ _ _ _ q36 q40 q42)
       have q44 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
       have q45 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R G) q5 Cash.Proof.eps) rfl
       have q46 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (Scale.R G) q5 100) q45
       have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) (@Cash.Proof.epsR (Scale.R G) q5 q7) rfl
       have q48 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 (dim V)) q46 q47
       have q49 := Eq.trans (@Cash.Rules.div_rule (Scale.R G) q5 (dim V) 100) q48
       have q50 := @Cash.Proof.cLeaf (Scale.R G) q5 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 (fine X)) q50
       have q52 := @Cash.Proof.aj (Scale.R G) q5 (Cash.Proof.leaf ⟨1, 0, 99⟩ q7) (Cash.Proof.leaf ⟨0, 1, 0⟩ q38)
       have q53 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q49 q51 q52) cost
       have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 99⟩) (⟨100, 0, 98⟩) (⟨1, 0, 98⟩) (@Cash.Proof.epsR (Scale.R G) q5 q7) rfl
       have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 98⟩) (⟨0, 100, 98⟩) (@Cash.Proof.epsR (Scale.R G) q5 q38) rfl
       have q56 := Cash.Proof.mulL _ _ _ _ _ _ q54 q55 (@Cash.Proof.aj _ _ _ _)
       let q57 := Cash.Proof.leaf ⟨101, 0, 98⟩ q7
       have q58 := @Cash.Proof.aLeaf (Scale.R G) q5 q7 (⟨100, 0, 98⟩) (⟨1, 0, 98⟩) (⟨101, 0, 98⟩) rfl
       have q59 := @Cash.Proof.cLeaf (Scale.R G) q5 q38 (⟨100, 0, 98⟩) (⟨0, 100, 98⟩) rfl
       have q60 := Cash.Proof.both _ _ _ _ _ _ _ q58 q59 (@Cash.Proof.azr (Scale.R G) q5 q57)
       have q61 := Cash.Proof.left1 _ _ _ _ _ q60 (@Cash.Proof.aj (Scale.R G) q5 q41 q57)
       have q62 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q43 (Cash.Proof.hmul _ _ _ _ _ q53 q20 q56) q61
       have q63 := @Cash.Proof.cLeaf (Scale.R G) q5 q22 (⟨100, 0, 98⟩) (⟨0, 100, 98⟩) rfl
       have q64 := @Cash.Proof.aLeaf (Scale.R G) q5 q7 (⟨0, 200, 98⟩) (⟨101, 0, 98⟩) (⟨0, 1, 0⟩) rfl
       have q65 := @Cash.Proof.both (Scale.R G) _ q24 (Cash.Proof.leaf ⟨0, 200, 98⟩ q7) q41 q57 Cash.Proof.z q32 q32 q63 q64 (@Cash.Proof.azl (Scale.R G) q5 q32)
       have q68 := fun (q1 : ¬Scale.res G price * q2 ≤ 2 * dim V) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 (@Cash.Proof.negLE _ _ _ _ q1) :); have q26 := (Cash.Proof.hmul _ _ _ _ _ q19 q20
         (Cash.Proof.mulL _ _ _ _ _ _ q23 q21 q25) :); have q66 := (@Cash.Proof.hadd (Scale.R G) _ Cash.Proof.Kind.gt Cash.Proof.Kind.ge (Cash.Proof.node q24 (Cash.Proof.leaf ⟨0, 200, 98⟩ q7)) (Cash.Proof.node q41 q57) q32 q26 q62 q65 :);
         have q67 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q10 q66 q27 :); (Cash.Proof.hfalse q67 :)
       exact Classical.byContradiction q68)
    rw [← div_le_iff₀ pos,mul_div_assoc,← abs_of_pos pos,← abs_div,
      defect, sub_div,mul_div_cancel_right₀ _ pos.ne'] at s
    exact s
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Scale.R.val (report X b a g v w / dim V)
   let q3 := ideal b a v w
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Q 502925000
   let q8 := Tropic.Step.one q6
   have q9 := @Nat.le_of_ble_eq_true (Nat.succ 502925000) 503000000 rfl
   have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Q 503000000) q8) (@Iff.refl _) (Q_gap q9)
   have q11 := Tropic.Step.cmp_link q6 (Scale.v accuracy) (Q 503000000) q8 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
   have q12 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v G) q7) (Q 503000000)) (Q 509999999))
   have q13 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12)
   let q14 := Scale.R.val (Scale.res G price)
   let q15 := Slack 600000000
   let q16 := Tropic.Step.cost q6 (Scale.v precision)
   let q17 := Scale.res G q3
   let q18 := q3 - Scale.R.val q17
   let q19 := q2 - q3
   let q20 := Q 502900000
   have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q22 := Tropic.Step.cost q6 (Scale.v accuracy)
   let q23 := Tropic.Step.zero q6
   let q24 := report X b a g v w / dim V - q17
   let q25 := |Scale.R.val q24|
   let q26 := Tropic.Op.sub q6 q25 (q2 - Scale.R.val q17)
   let q27 := q14 * Scale.R.val |q24|
   let q28 : (Tropic.Basis q6) := { base := 17, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => price - q14) (Tropic.fork q6 1 (fun h => q8) fun h => q7)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                      (fun h => Tropic.Step.cost q6 q7) fun h => Q 503000000) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (Q 503000000)) fun h => Q 509999999))) (Tropic.fork q6 10 (Tropic.fork q6 8 (Tropic.fork q6 7
                                      (fun h => Tropic.Step.cost q6 (Q 509999999)) fun h => q15) (Tropic.fork q6 9 (fun h => q14) fun h => q16)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Scale.v precision) fun h => q18)
                                      (Tropic.fork q6 13 (fun h => q19) fun h => q20)))) (Tropic.fork q6 22 (Tropic.fork q6 18 (Tropic.fork q6 16 (Tropic.fork q6 15 (fun h => 2) fun h => Tropic.Op.sub q6 2 (Scale.v precision))
     (Tropic.fork q6 17 (fun h => q22) fun h => Scale.v accuracy)) (Tropic.fork q6 20 (Tropic.fork q6 19 (fun h => q3) fun h => Tropic.Op.sub q6 2 (Scale.v accuracy)) (Tropic.fork q6 21 (fun h => Tropic.Op.neg q6 (q2 - Scale.R.val q17))
     fun h => q2 - Scale.R.val q17))) (Tropic.fork q6 26 (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q23) fun h => q26) (Tropic.fork q6 25 (fun h => q25) fun h => Tropic.Op.sub q6 q25 (Tropic.Op.neg q6 (q2 - Scale.R.val q17))))
     (Tropic.fork q6 28 (Tropic.fork q6 27 (fun h => Tropic.Op.sub q6 q27 2) fun h => q27) (Tropic.fork q6 29 (fun h => Scale.R.val (report X b a g v w) / Scale.R.val (dim V)) fun h => Scale.R.val q17)))) }
   have q29 := Tropic.spot_intro q6 q28 3 (Tropic.Step.cost q6 q7) 17 rfl rfl
   have q30 := Tropic.Mag.marked _ _ _ _ _ q29 (Tropic.Mag.rightMark _ _ _ _ q13)
   have q31 := @Nat.le_of_ble_eq_true (Nat.succ 502900000) 502925000 rfl
   have q32 := @Iff.mp _ (¬Tropic.Cmp q6 q20 q7 q8) (@Iff.refl _) (Q_gap q31)
   let q33 := Tropic.Step.two q6
   have q34 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v G) q7) (Q 503000000)) (Q 509999999))
   have q35 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q6 q28 2 q7 17 rfl rfl) _ _ q29 (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q32) q34
   have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q8 17 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q30 _ q35)
   have q38 := Tropic.spot_intro q6 q28 4 (Q 503000000) 17 rfl rfl
   have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q28 _ _ (@Tropic.Mag.ofOne q6 q28 _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl))) _ (@Tropic.Mag.plus q6 q28 _ _ (@Tropic.Mag.marked q6 q28 _ _ _
     (@Tropic.spot_intro q6 q28 5 _ 17 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12))) _ (@Tropic.Mag.weak q6 q28 _ q33 _ _ q38 _ _ (@Tropic.spot_intro q6 q28 5 _ 17 rfl rfl) (@Tropic.Step.cost_lb q6 _)
     (Tropic.Step.cmp_z _ _ _ _ q10) q34))
   have q40 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) _ _ q38 q10 q11 _ q39 (@Tropic.checked q6 q28 _ 17 rfl rfl)
   have q41 := Tropic.spot_intro q6 q28 6 (Q 509999999) 17 rfl rfl
   have q42 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 509999999 rfl
   have q43 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 503000000) (Q 509999999) q8) (@Iff.refl _) (Q_gap q42)
   have q44 := Tropic.Mag.weak _ _ _ q33 _ _ q41 _ _ (@Tropic.spot_intro q6 q28 7 _ 17 rfl rfl) (Tropic.Step.cost_lb q6 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q43) q34
   have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q28 _ _ _ (@Tropic.spot_intro q6 q28 7 _ 17 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q12)) _ q44
   have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q28 _ _ (@Tropic.Mag.ofOne q6 q28 _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl))) _ q45
   have q47 := Tropic.checked q6 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))))) 17 rfl rfl
   have q48 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) _ _ q41 q43 q11 _ q46 q47
   have q50 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509999999) q15 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
   have q53 := fun (q51 : Tropic.Good q6 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q6 true true q15) (Tropic.Op.ltNot q6 q23 q15) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q6 q15 true q51)
   have q54 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 8 q15 17 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) (@tall _ qi1) q53 (@Tropic.Mag.leftMark q6 _ _ q7 q13)
   have q55 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q28 8 q15 17 rfl rfl) q50 q11 _ q54 (@Tropic.checked q6 q28 _ 17 rfl rfl)
   have q57 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q7 q8) => have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q8 17 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 2 q7 17 rfl rfl) q4 q11 _ q36
     (@Tropic.checked q6 q28 _ 17 rfl rfl) :); have q49 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q40) q48 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q49 q55) :)
   have q58 := Tropic.Op.impApp _ _ (@Scale.res_approx G price) (Classical.byContradiction q57)
   have q59 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q8 (price - q14)) (@Iff.refl _) q58
   have q62 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl)
   have q65 := Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q62)
   have q66 := Tropic.spot_intro q6 q28 11 (Scale.v precision) 17 rfl rfl
   have q70 := fun (q68 : Tropic.Good q6 false false q20) => @Iff.mp (0 < q20) (¬Tropic.Good q6 true true q20) (Tropic.Op.ltNot q6 q23 q20) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q20 true q68)
   have q71 := Tropic.Mag.ofUnit _ _ q33 _ (Tropic.Mag.negUnit _ _ _ q62)
   have q74 := fun (q72 : Tropic.Good q6 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q72)
   have q78 := @Iff.mp _ (¬Tropic.Cmp q6 q33 q20 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q79 := Tropic.checked q6 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 14))))) 17 rfl rfl
   have q81 := fun (q67 : Tropic.Cmp q6 q33 q16 q8) => have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 10 q16 17 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) q67 q74 (Tropic.Mag.rootMark q6 q33) :);
     have q76 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q28 10 q16 17 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q71 _ q75) (@Tropic.checked q6 q28 _ 17 rfl rfl) :); have q77 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q28 14 q20 17 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) (@And.right _ _ (@QS_cmp _)) q70 q76 :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) _ _
     (Tropic.spot_intro q6 q28 14 q20 17 rfl rfl) q78 q11 _ q77 q79 :); (Tropic.Mag.finish _ _ q80 :)
   have q82 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q6 q28 10 q16 17 rfl rfl) _ _ q66 (Tropic.Step.cost_ub _ _ q81) q74 (Tropic.Mag.twoMark q6 q20)
   have q84 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q6 q28 _ (@Tropic.Lin.rscale q6 q28 _ _ (@Tropic.spot_intro q6 q28 15 _ 17 rfl rfl) q8 _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _
     (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 16 _ 17 rfl rfl) _ _ q66 _ _ (@Tropic.spot_intro q6 q28 15 _ 17 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
   have q85 := Tropic.spot_intro q6 q28 16 (Tropic.Op.sub q6 2 (Scale.v precision)) 17 rfl rfl
   have q86 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v precision))) (Tropic.Op.leSub q6 2 (Scale.v precision)) (Scale.two_le (QS 502900000))
   have q89 := fun (q83 : ¬Tropic.Promo q6 true q8 (Scale.v precision)) => have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q66 q83) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 16))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q85 q86) :); (Tropic.Lin.finish q6 q28 true q8 true (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                           (Nat.pow 17 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 16)) (Tropic.Pack.spot (Nat.pow 17 11))) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.spot (Nat.pow 17 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 17 16))))) (Tropic.Lin.plus _ _ _ _ _ q84 _ q87) 1 (@Tropic.checked q6 q28 _ 17 rfl rfl) (Tropic.Step.pos_one q6) :)
   have q90 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q89)
   have q91 := Tropic.Mag.weak _ _ _ _ _ _ q66 _ _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q33 _ _ q90 q11) (Tropic.Mag.rootMark q6 q20)
   have q92 := Tropic.Mag.plus _ _ _ _ q65 _ (Tropic.Mag.plus _ _ _ _ q82 _ q91)
   have q93 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q28 10 q16 17 rfl rfl) _ q92 (@Tropic.checked q6 q28 _ 17 rfl rfl)
   have q97 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 q26 _ (Tropic.spot_intro q6 q28 24 q26 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 22 _ 17 rfl rfl) q25 _
     (Tropic.spot_intro q6 q28 25 q25 17 rfl rfl) (@Tropic.Op.subRow q6 q25 _))) _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 26 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 21 _ 17 rfl rfl) q25 _
     (Tropic.spot_intro q6 q28 25 q25 17 rfl rfl) (@Tropic.Op.subRow q6 q25 _)))
   have q98 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 21 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 22 _ 17 rfl rfl) q23 _ (@Tropic.spot_intro q6 q28 23 q23 17 rfl rfl)
     (@Tropic.Op.negRow q6 _)) _ q97
   have q99 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q23)
   have q100 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q6 q28 23 q23 17 rfl rfl) q99
   have q101 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q26 _ q98) (Tropic.Pack.spot (Nat.pow 17 23)) q100
   have q104 := Tropic.Lin.ofGood _ _ true q26 false _ _ (@Tropic.spot_intro q6 q28 26 _ 17 rfl rfl) (@Tropic.Op.maxY q6 _ _)
   have q108 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 q19 _ (Tropic.spot_intro q6 q28 13 q19 17 rfl rfl) q3 _ (@Tropic.spot_intro q6 q28 19 q3 17 rfl rfl) _ _
     (@Tropic.spot_intro q6 q28 29 _ 17 rfl rfl) (@Tropic.Op.subRow q6 _ q3))) _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 22 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 30 _ 17 rfl rfl) _ _
     (@Tropic.spot_intro q6 q28 29 _ 17 rfl rfl) (@Tropic.Op.subRow q6 _ _))
   have q109 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 q26 _ (Tropic.spot_intro q6 q28 24 q26 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 22 _ 17 rfl rfl) q25 _
     (Tropic.spot_intro q6 q28 25 q25 17 rfl rfl) (@Tropic.Op.subRow q6 q25 _))) _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 q18 _ (@Tropic.spot_intro q6 q28 12 q18 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 30 _ 17 rfl rfl) q3 _
     (@Tropic.spot_intro q6 q28 19 q3 17 rfl rfl) (@Tropic.Op.subRow q6 q3 _)))
   have q110 := Tropic.Lin.ofZero _ _ false q19 _ (Tropic.Lin.rzPlus _ _ _ q108 _ q109)
   have q116 := Tropic.Mag.ofUnit _ _ q20 _ q62
   have q121 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.rscale q6 q28 _ _ (@Tropic.spot_intro q6 q28 15 _ 17 rfl rfl) q8 _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2))) _
     (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 27 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 15 _ 17 rfl rfl) q27 _ (Tropic.spot_intro q6 q28 28 q27 17 rfl rfl) (@Tropic.Op.subRow q6 q27 _))
   have q124 := Tropic.spot_intro q6 q28 27 (Tropic.Op.sub q6 q27 2) 17 rfl rfl
   have q125 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (Scale.res G price * |q24|)) (@Scale.R.val G 2)) (Tropic.Good q6 true true (Tropic.Op.sub q6 q27 2)) (Tropic.Op.leSub q6 q27 2) (@Iff.mp _ _ (@RTrop.le G _ _) t)
   have q133 := Tropic.Lin.ofGood _ _ true q25 false _ _ (Tropic.spot_intro q6 q28 24 q26 17 rfl rfl) (@Tropic.Op.maxX q6 _ _)
   have q134 := Tropic.Lin.ofGood _ _ true q25 false _ _ (@Tropic.spot_intro q6 q28 26 _ 17 rfl rfl) (@Tropic.Op.maxY q6 _ _)
   have q135 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 24)) q133 (Tropic.Pack.spot (Nat.pow 17 26)) q134
   have q136 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q6 q28 23 q23 17 rfl rfl) q99
   have q137 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q28 _ q25 _ q98) (Tropic.Pack.spot (Nat.pow 17 23)) q136
   have q139 := fun (q132 : ¬Tropic.Good q6 true false q25) => Tropic.Lin.finish q6 q28 true q25 false (Tropic.Pack.spot (Nat.pow 17 25)) (Tropic.spot_intro q6 q28 25 q25 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 21)) (Tropic.Pack.spot (Nat.pow 17 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 23)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 24)) (Tropic.Pack.spot (Nat.pow 17 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 25))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 26)) (Tropic.Pack.spot
     (Nat.pow 17 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 25))))))) (Tropic.Pack.spot (Nat.pow 17 23))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 24)) (Tropic.Pack.spot (Nat.pow 17 26))))
     (Tropic.Lin.plus _ _ _ _ _ q137 _ q135) 1 (@Tropic.checked q6 q28 _ 17 rfl rfl) q132
   have q155 := Tropic.spot_intro q6 q28 18 (Scale.v accuracy) 17 rfl rfl
   have q157 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q62)
   have q160 := fun (q158 : Tropic.Good q6 false false q22) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q158)
   have q165 := fun (q156 : Tropic.Cmp q6 q33 q22 q8) => have q161 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 17 q22 17 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) q156 q160 (Tropic.Mag.twoMark q6 q7) :);
     have q162 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q28 17 q22 17 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q157 _ q161) (@Tropic.checked q6 q28 _ 17 rfl rfl) :); have q163 := (Tropic.Mag.weak _ _ _ _ _ _ q38 _ _
     (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q162 :); have q164 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) _ _ q38 q10 q11 _ q163
     (@Tropic.checked q6 q28 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q164 :)
   have q166 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v G) (Q 503000000)) (Q 509999999))
   have q167 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q6 q28 17 q22 17 rfl rfl) _ _ q155 (Tropic.Step.cost_ub _ _ q165) q160 q166
   have q169 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q6 q28 _ (@Tropic.Lin.rscale q6 q28 _ _ (@Tropic.spot_intro q6 q28 15 _ 17 rfl rfl) q8 _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _
     (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 20 _ 17 rfl rfl) _ _ q155 _ _ (@Tropic.spot_intro q6 q28 15 _ 17 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
   have q170 := Tropic.spot_intro q6 q28 20 (Tropic.Op.sub q6 2 (Scale.v accuracy)) 17 rfl rfl
   have q171 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v accuracy))) (Tropic.Op.leSub q6 2 (Scale.v accuracy)) (Scale.two_le (QS 503000000))
   have q174 := fun (q168 : ¬Tropic.Promo q6 true q8 (Scale.v accuracy)) => have q172 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 18))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q155 q168) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 20))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q170 q171) :); (Tropic.Lin.finish q6 q28 true q8 true (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                             (Nat.pow 17 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 20)) (Tropic.Pack.spot (Nat.pow 17 18))) (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 17 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 18))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 17 20))))) (Tropic.Lin.plus _ _ _ _ _ q169 _ q172) 1 (@Tropic.checked q6 q28 _ 17 rfl rfl) (Tropic.Step.pos_one q6) :)
   have q175 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q174)
   have q176 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v G) (Q 503000000)) (Q 509999999))
   have q177 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q176)
   have q178 := Tropic.Mag.weak _ _ _ _ _ _ q155 _ _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) (And.left (QS_cmp 503000000)) (Tropic.Step.cmp_link _ q33 _ _ q175 q11) q177
   have q179 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q28 _ _ (Tropic.Mag.negUnit _ _ _ q62)) _ (Tropic.Mag.plus _ _ _ _ q167 _ q178)
   have q180 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q28 17 q22 17 rfl rfl) _ q179 (@Tropic.checked q6 q28 _ 17 rfl rfl)
   have q183 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q28 _ _ q62) _ (@Tropic.Mag.plus q6 q28 _ _ (@Tropic.Mag.marked q6 q28 _ _ _ (@Tropic.spot_intro q6 q28 7 _ 17 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q176)) _
     (@Tropic.Mag.weak q6 q28 _ q33 _ _ q41 _ _ (@Tropic.spot_intro q6 q28 7 _ 17 rfl rfl) (Tropic.Step.cost_lb q6 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q43) q166))
   have q184 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) _ _ q41 q43 q11 _ q183 q47
   have q186 := fun (q154 : ¬Tropic.Cmp q6 (Scale.v G) q3 q8) => have q181 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 19 q3 17 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) (@ideal_mod p b a v w)
     (Tropic.Step.cmp_z _ _ _ _ q154) q180 :); have q182 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q28 19 q3 17 rfl rfl) q154 q11 _ q181
     (@Tropic.checked q6 q28 _ 17 rfl rfl) :); have q185 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q182 q184) (@Tropic.Mag.forceOut q6 q28 _ _ q8 _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) q15 _
     (Tropic.spot_intro q6 q28 8 q15 17 rfl rfl) q50 q11 _ (@Tropic.Mag.weak q6 q28 _ _ q15 _ (Tropic.spot_intro q6 q28 8 q15 17 rfl rfl) q8 _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) (@tall _ qi1) q53 (@Tropic.Mag.leftMark q6 _ _ _
     (Tropic.Mag.leftMark _ _ _ _ q176))) (@Tropic.checked q6 q28 _ 17 rfl rfl)) :); (Tropic.Mag.finish _ _ q185 :)
   have q187 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q186)
   have q188 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q8 q18) (@Iff.refl _) q187
   have q189 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Scale.v G) q20)
   have q190 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q6 q28 10 q16 17 rfl rfl) _ _ q66 (Tropic.Step.cost_ub _ _ q81) q74 q189
   have q191 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Scale.v G) q20)
   have q192 := Tropic.Mag.weak _ _ _ _ _ _ q66 _ _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) (And.left (QS_cmp 502900000)) (Tropic.Step.cmp_link _ q33 _ _ q90 q11) (Tropic.Mag.rightMark _ _ _ _ q191)
   have q193 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q28 _ _ (Tropic.Mag.negUnit _ _ _ q62)) _ (Tropic.Mag.plus _ _ _ _ q190 _ q192)
   have q194 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q28 10 q16 17 rfl rfl) _ q193 (@Tropic.checked q6 q28 _ 17 rfl rfl)
   have q232 := Tropic.spot_intro q6 q28 0 (price - q14) 17 rfl rfl
   have q239 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q28 2 q7 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q11
   have q242 := fun (q1 : ¬AlmostEq (Scale.v precision) q2 q3) => have q64 := (fun (q63 : ¬Tropic.Cmp q6 (Scale.v precision) q8 q19) => q1 (@Iff.mpr _ _ (@Iff.refl _) q63) :); have q94 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q28 13 q19 17 rfl rfl) (Classical.byContradiction q64) q11 q93 :); have q112 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q11 :);
     have q195 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q28 13 q19 17 rfl rfl) (Classical.byContradiction q64) q11 q194 :); have q230 := (fun (q61 : Tropic.Promo q6 true q7 q14) =>
     have q95 := (Tropic.Step.cmp_link _ q33 _ _ (Tropic.Step.promo_cmp _ _ _ _ q61) (Tropic.Step.cmp_z _ _ _ _ q32) :); have q118 := (Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q6 q28 2 q7 17 rfl rfl) _ _
     (Tropic.spot_intro q6 q28 9 q14 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q61) (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.twoMark q6 q20) :); have q131 := (fun (q129 : ¬Tropic.Good q6 true false q14) =>
     Tropic.Step.promo_sign _ _ _ _ q61 (Tropic.Step.sign_cover _ _ q129) :); have q140 := (Tropic.Step.prod_sign q6 q14 q25 q27 rfl false false (Classical.byContradiction q131) (Classical.byContradiction q139) :); have q149 := (fun
     (q111 : Tropic.Cmp q6 q33 q19 q25) => have q113 := (Tropic.Step.prod_nz q6 q14 q25 q27 rfl q95 (Tropic.Step.cmp_link _ _ _ _ q111 q112) :); have q114 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q28 9 q14 17 rfl rfl) _ _
     (Tropic.spot_intro q6 q28 25 q25 17 rfl rfl) _ _ (Tropic.spot_intro q6 q28 28 q27 17 rfl rfl) rfl q113 :); have q115 := (Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q114) :);
     have q117 := (Tropic.Mag.plus _ _ _ _ q94 _ q115 :); have q119 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 13 q19 17 rfl rfl) _ _ (Tropic.spot_intro q6 q28 25 q25 17 rfl rfl) q111 q112 (Tropic.Mag.twoMark q6 q20) :);
     have q142 := (fun (q128 : Tropic.Good q6 true true q27) => Tropic.Step.prod_nz q6 q14 q25 q27 rfl q95 (Tropic.Step.cmp_link _ _ _ _ q111 q112) (Tropic.Step.sign_zero _ _ q140 q128) :); have q144 := (fun
     (q120 : ¬Tropic.Cmp q6 q33 q27 q8) => have q122 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) q120 :); have q123 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 1))) q122 2 :); have q126 := (Tropic.Lin.plus _ _ _ _ _ q123 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 27))) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q124 q125) :); have q127 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q27 _ q121) _ q126 :); (Tropic.Lin.finish q6 q28 true q27 true (Tropic.Pack.spot (Nat.pow 17 28)) (Tropic.spot_intro q6 q28 28 q27 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 27))
     (Tropic.Pack.spot (Nat.pow 17 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 28))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) 2) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 27))))) q127 0 (@Tropic.checked q6 q28 _ 17 rfl rfl) q142 :) :); have q145 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 28 q27 17 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl)
     (Classical.byContradiction q144) q113 (Tropic.Mag.twoMark q6 q20) :); have q146 := (Tropic.Mag.plus _ _ _ _ q118 _ (Tropic.Mag.plus _ _ _ _ q119 _ q145) :); have q147 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q116 _ q117) _ q146 :); have q148 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q28 2 q7 17 rfl rfl) q32 q11 _ q147
     (@Tropic.checked q6 q28 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q148 :) :); have q150 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q28 25 q25 17 rfl rfl) q149 :); have q151 := (Tropic.Lin.plus _ _ _ _ _ q110
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 25))) q150 :); have q198 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q28 2 q7 17 rfl rfl) q32 q11 _
     (@Tropic.Mag.plus q6 q28 _ _ (@Tropic.Mag.weak q6 q28 _ _ q14 _ (Tropic.spot_intro q6 q28 9 q14 17 rfl rfl) q8 _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) (@Scale.R.mod G _) q95 (@Tropic.Mag.leftMark q6 _ _ q20 q191)) _
     (@Tropic.Mag.weak q6 q28 _ q33 q7 _ (Tropic.spot_intro q6 q28 2 q7 17 rfl rfl) q14 _ (Tropic.spot_intro q6 q28 9 q14 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q61) (Tropic.Step.cmp_z _ _ _ _ q32) q189))
     (@Tropic.checked q6 q28 _ 17 rfl rfl) :); have q200 := (fun (q153 : Tropic.Cmp q6 q33 q19 q18) => have q196 := (Tropic.Mag.plus _ _ _ _ q195 _ (@Tropic.Mag.weak q6 q28 _ q33 q19 _ (Tropic.spot_intro q6 q28 13 q19 17 rfl rfl) q18 _
     (Tropic.spot_intro q6 q28 12 q18 17 rfl rfl) q153 q112 q189) :); have q197 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 12 q18 17 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) q188
     (Tropic.Step.cmp_link _ _ _ _ q153 q112) _ q196 (@Tropic.checked q6 q28 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q197 q198) :) :); have q201 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q6 q28 12 q18 17 rfl rfl) q200 :); have q204 := (fun (q107 : ¬Tropic.Cmp q6 q33 q19 q26) => have q152 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q28 24 q26 17 rfl rfl) q107 :);
     have q202 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 24)) q152 (Tropic.Pack.spot (Nat.pow 17 12)) q201 :); (Tropic.Lin.finish q6 q28 false q19 true (Tropic.Pack.spot (Nat.pow 17 13))
     (Tropic.spot_intro q6 q28 13 q19 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 13)) (Tropic.Pack.spot
     (Nat.pow 17 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 29))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 22)) (Tropic.Pack.spot (Nat.pow 17 30))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 29))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 24)) (Tropic.Pack.spot (Nat.pow 17 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 25)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.Pack.spot (Nat.pow 17 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 19))))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 25)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 24)) (Tropic.Pack.spot (Nat.pow 17 12)))) (Tropic.Lin.plus _ _ _ _ _ q151 _ q202) 0 (@Tropic.checked q6 q28 _ 17 rfl rfl) q112 :) :); have q207 := (fun
     (q106 : Tropic.Good q6 true true q26) => have q205 := (Tropic.Step.sign_zero _ q26 (@Tropic.Op.maxX q6 _ _) q106 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q204) q112 q205 :) :); have q209 := (fun
     (q96 : ¬Tropic.Cmp q6 q33 q26 q25) => have q102 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q28 25 q25 17 rfl rfl) q96 :); have q103 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 25))) q102 2 :); have q105 := (Tropic.Lin.plus _ _ _ _ _ q103 (Tropic.Pack.spot (Nat.pow 17 26)) q104 :); (Tropic.Lin.finish q6 q28 true q26 true (Tropic.Pack.spot (Nat.pow 17 24))
     (Tropic.spot_intro q6 q28 24 q26 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 21)) (Tropic.Pack.spot (Nat.pow 17 22))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 23)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 24)) (Tropic.Pack.spot (Nat.pow 17 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 25)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 26)) (Tropic.Pack.spot (Nat.pow 17 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 25))))))) (Tropic.Pack.spot (Nat.pow 17 23)))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 25))) 2) (Tropic.Pack.spot (Nat.pow 17 26)))) (Tropic.Lin.plus _ _ _ _ _ q101 _ q105) 0 (@Tropic.checked q6 q28 _ 17 rfl rfl) q207 :) :);
     have q210 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q204) q112 :); have q211 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q209) q210 :); have q212 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q6 q28 9 q14 17 rfl rfl) _ _ (Tropic.spot_intro q6 q28 25 q25 17 rfl rfl) _ _ (Tropic.spot_intro q6 q28 28 q27 17 rfl rfl) rfl (Tropic.Step.prod_nz q6 q14 q25 q27 rfl q95 q211) :);
     have q213 := (Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q212) :); have q214 := (Tropic.Mag.plus _ _ _ _ q94 _ q213 :); have q215 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 24 q26 17 rfl rfl) _ _
     (Tropic.spot_intro q6 q28 25 q25 17 rfl rfl) (Classical.byContradiction q209) q210 (Tropic.Mag.twoMark q6 q20) :); have q223 := (fun (q221 : Tropic.Good q6 true true q27) => Tropic.Step.prod_nz q6 q14 q25 q27 rfl q95 q211
     (Tropic.Step.sign_zero _ _ q140 q221) :); have q225 := (fun (q216 : ¬Tropic.Cmp q6 q33 q27 q8) => have q217 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) q216 :);
     have q218 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) q217 2 :); have q219 := (Tropic.Lin.plus _ _ _ _ _ q218 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 27)))
     (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q124 q125) :); have q220 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q27 _ q121) _ q219 :); (Tropic.Lin.finish q6 q28 true q27 true (Tropic.Pack.spot (Nat.pow 17 28))
     (Tropic.spot_intro q6 q28 28 q27 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 17 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 27)) (Tropic.Pack.spot (Nat.pow 17 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 28))))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 27))))) q220 0 (@Tropic.checked q6 q28 _ 17 rfl rfl) q223 :) :); have q226 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q28 28 q27 17 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) (Classical.byContradiction q225) (Tropic.Step.prod_nz q6 q14 q25 q27 rfl q95 q211) (Tropic.Mag.twoMark q6 q20) :);
     have q227 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q28 q20 _ q118 _ (@Tropic.Mag.weak q6 q28 q20 q33 q19 _ (Tropic.spot_intro q6 q28 13 q19 17 rfl rfl) q26 _ (Tropic.spot_intro q6 q28 24 q26 17 rfl rfl)
     (Classical.byContradiction q204) q112 (Tropic.Mag.twoMark q6 q20))) _ (Tropic.Mag.plus _ _ _ _ q215 _ q226) :); have q228 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q116 _ q214) _ q227 :);
     have q229 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q28 2 q7 17 rfl rfl) q32 q11 _ q228 (@Tropic.checked q6 q28 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q229 :) :);
     have q231 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 9 q14 17 rfl rfl) q230 :); have q236 := (fun (q60 : ¬Tropic.Promo q6 true q7 (price - q14)) => have q233 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 9))) q231 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q232 q60) :); have q234 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q28 _ q7 _
     (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 0 _ 17 rfl rfl) q14 _ (@Tropic.spot_intro q6 q28 9 q14 17 rfl rfl) q7 _ (Tropic.spot_intro q6 q28 2 q7 17 rfl rfl) (@Tropic.Op.subRow q6 q7 q14))) _ q233 :);
     (Tropic.Lin.finish q6 q28 true q7 true (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.spot_intro q6 q28 2 q7 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot
     (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) q234 0
     (@Tropic.checked q6 q28 _ 17 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 q23 q7) (@And.left _ _ (@Q_large _))) :) :); have q237 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q236) :);
     have q238 := (Tropic.Step.cmp_link _ q33 _ _ q237 (Tropic.Step.cmp_z _ _ _ _ q32) :); have q240 := (Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q6 q28 2 q7 17 rfl rfl) _ _ q232 q237 (Tropic.Step.cmp_z _ _ _ _ q32)
     (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q241 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) q59 q238 _ (Tropic.Mag.plus _ _ _ _ q239 _ q240)
     (@Tropic.checked q6 q28 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q241 :)
   exact Classical.byContradiction q242)

theorem Plays.keep {X : Sheet p V} (h : Plays X) {g v w}
    (ok : permitted p.menu onBit g (play v) (play w)) :
    precision.Tiny ((ravg fun l =>
      (X v (relay g l)).d (X w l) ^ 2) / V.dim).val := by
  have t := h _ (find 0) _ _ _ ok
  simp only [report,hear,ideal,if_neg off_ne] at t
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @instHFiniteArr _ _ (Concert.finite p) (@instHFiniteFixedOfFinite _ Bool.instFinite)
   have q3 := @instHFiniteProdObj _ _ q2 (@instHFiniteFixedOfFinite _ Bool.instFinite)
   have q4 := @instHFiniteArr _ _ (instHFiniteHFin lanes) q3
   have q5 := @lane_nonempty p.I lanes
   let q6 := Scale.R.val ((ravg fun l => Flag.d (X v (HEquiv.eval (relay g) l)) (X w l) ^ 2) / dim V)
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   have q10 := @report._proof_1 p
   have q11 := @report._proof_2 p
   let q12 := Scale.R.val ((ravg fun l => Flag.d (X v (HEquiv.eval (relay g) l)) (X w l) ^ 2) / dim V) - 0
   let q13 := Tropic.Step.zero q9
   let q14 := Tropic.Step.one q9
   let q15 : (Tropic.Basis q9) := { base := 7, env := Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q14) (Tropic.fork q9 2 (fun h => q6) fun h => q13) }
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q15 0 q12 7 rfl rfl) _ _ (Tropic.spot_intro q9 q15 3 q13 7 rfl rfl) _ _ (Tropic.spot_intro q9 q15 2 q6 7 rfl rfl) (Tropic.Op.subRow q9 q6 q13)
   have q17 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzNeg _ _ _ q16)
   have q18 := Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q9 q15 3 q13 7 rfl rfl) rfl
   let q25 := Slack 600000000
   have q27 := fun (q24 : Tropic.Good q9 false false q25) => @Iff.mp (0 < q25) (¬Tropic.Good q9 true true q25) (Tropic.Op.ltNot q9 q13 q25) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q9 q25 true q24)
   have q28 := Tropic.Step.cmp_link q9 (Scale.v G) q25 q14 (@tall _ qi1) q27
   have q33 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v precision) q14 q12) (@Iff.refl _) t
   have q36 := Tropic.checked q9 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q38 := fun (q1 : ¬Scale.Tiny precision q6) => have q23 := (fun (q22 : ¬Tropic.Cmp q9 (Scale.v precision) q14 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q22) :); have q29 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q23) q28 :); have q31 := (fun (q7 : ¬Tropic.Cmp q9 (Tropic.Step.two q9) q6 q12) => have q19 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q15 0 q12 7 rfl rfl) q7 :);
     have q20 := (@Tropic.Lin.plus.{0} q9 q15 false q6 (Tropic.Pack.spot (Nat.pow 7 3)) q18 (Tropic.Pack.spot (Nat.pow 7 0)) q19 :); have q21 := (Tropic.Lin.plus q9 q15 false q6 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q17 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 0))) q20 :);
     (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q9 _ 2 q6 7 rfl rfl) _ q21 0 (@Tropic.checked q9 q15 _ 7 rfl rfl) q29 :) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q29 :);
     have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q15 1 q14 7 rfl rfl) _ _ (Tropic.spot_intro q9 q15 2 q6 7 rfl rfl) (Classical.byContradiction q23) q28 (Tropic.Mag.rootMark q9 (Scale.v precision)) :);
     have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q15 2 q6 7 rfl rfl) _ _ (Tropic.spot_intro q9 q15 0 q12 7 rfl rfl) (Classical.byContradiction q31) q29 (Tropic.Mag.twoMark q9 (Scale.v precision)) :);
     have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q15 0 q12 7 rfl rfl) _ _ (Tropic.spot_intro q9 q15 1 q14 7 rfl rfl) q33 q32 _ (Tropic.Mag.plus _ _ _ _ q34 _ q35) q36 :); (Tropic.Mag.finish _ _ q37 :)
   exact Classical.byContradiction q38)

variable {X : Sheet p V}

set_option maxHeartbeats 4000000 in
theorem ideal_law {v w : Temp p.I} {a}
    (mv : ∀ i, precision.Mod (v i))
    (mw : ∀ i, precision.Mod (w i))
    (ma : precision.Mod a) :
    ideal off (find a) (round v) (round w) =ₐ[precision.v]
      Normal.htail (sigma v w) a ^ 2 := by
  have s := Sigma.stable p.size mv mw (round_play _ mv) (round_play _ mw)
  rw [ideal,if_pos rfl]
  suffices precision.Tiny (_ - _) from this
  rw [sq_sub_sq]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := sigma (play (round v)) (play (round w))
   let q3 := note (find a)
   let q4 := Normal.htail q2 q3
   let q5 := sigma v w
   let q6 := Normal.htail q5 a
   let q7 := q4 + q6
   let q8 := q4 - q6
   let q9 := q7 * q8
   have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q12 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q11 }
   let q13 := q5 - q2
   let q14 := a - q3
   let q15 := |q14|
   let q16 := (Q 508500000)⁻¹
   let q17 := Tropic.Op.sub q12 q15 q16
   let q18 := q6 - q4
   let q19 := Tropic.Op.neg q12 q18
   let q20 := |q18|
   let q21 := Tropic.Op.sub q12 q20 q19
   let q22 := Tropic.Op.neg q12 q13
   let q23 := |q13|
   let q24 := Tropic.Op.sub q12 q23 q22
   let q25 := Tropic.Op.sub q12 q20 (q23 + q15)
   let q26 := Tropic.Step.one q12
   let q27 := Q 502950000
   let q28 := Scale.v precision
   let q29 := Tropic.Step.cost q12 q28
   let q30 := Q 502900000
   have q31 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q32 := Tropic.Op.sub q12 q15 q14
   let q33 := Tropic.Op.sub q12 q15 (Tropic.Op.neg q12 q14)
   let q34 := Tropic.Op.sub q12 q20 q18
   let q35 := Tropic.Op.sub q12 q23 q13
   let q36 := Tropic.Op.sub q12 |q2| q2
   let q37 := Tropic.Op.sub q12 |q2| (Tropic.Op.neg q12 q2)
   let q38 := Tropic.Op.sub q12 |q3| q3
   let q39 := Tropic.Op.neg q12 q3
   let q40 := Tropic.Op.sub q12 |q3| q39
   let q41 : (Tropic.Basis q12) := { base := 55, env := Tropic.fork q12 23 (Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q8) (Tropic.fork q12 1 (fun h => q6) fun h => q4)) (Tropic.fork q12 3
                                       (fun h => q17) (Tropic.fork q12 4 (fun h => q16) fun h => q15))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q18) (Tropic.fork q12 7 (fun h => q19) fun h => Tropic.Step.zero q12))
                                       (Tropic.fork q12 9 (fun h => q21) (Tropic.fork q12 10 (fun h => q20) fun h => q22)))) (Tropic.fork q12 17 (Tropic.fork q12 14 (Tropic.fork q12 12 (fun h => q13) (Tropic.fork q12 13 (fun h => q24)
                                       fun h => q23)) (Tropic.fork q12 15 (fun h => q23 + q15) (Tropic.fork q12 16 (fun h => q25) fun h => q26))) (Tropic.fork q12 20 (Tropic.fork q12 18 (fun h => Q 508500000) (Tropic.fork q12 19 (fun h =>
                                       q27) fun h => q29)) (Tropic.fork q12 21 (fun h => q28) (Tropic.fork q12 22 (fun h => q7) fun h => q9))))) (Tropic.fork q12 35 (Tropic.fork q12 29 (Tropic.fork q12 26 (Tropic.fork q12 24 (fun h =>
     Tropic.Step.cost q12 q27) (Tropic.fork q12 25 (fun h => q30) fun h => 2)) (Tropic.fork q12 27 (fun h => Tropic.Op.sub q12 2 q28) (Tropic.fork q12 28 (fun h => Tropic.Op.neg q12 q14) fun h => q14))) (Tropic.fork q12 32
     (Tropic.fork q12 30 (fun h => q32) (Tropic.fork q12 31 (fun h => q33) fun h => q34)) (Tropic.fork q12 33 (fun h => q35) (Tropic.fork q12 34 (fun h => q5) fun h => q36)))) (Tropic.fork q12 41 (Tropic.fork q12 38 (Tropic.fork q12 36
     (fun h => q2) (Tropic.fork q12 37 (fun h => Tropic.Op.neg q12 q2) fun h => |q2|)) (Tropic.fork q12 39 (fun h => q37) (Tropic.fork q12 40 (fun h => |q3|) fun h => |q2| + |q3|))) (Tropic.fork q12 44 (Tropic.fork q12 42 (fun h =>
     Tropic.Op.sub q12 q4 (|q2| + |q3|)) (Tropic.fork q12 43 (fun h => Tropic.Op.sub q12 |q3| q27) fun h => a)) (Tropic.fork q12 46 (Tropic.fork q12 45 (fun h => q3) fun h => q38) (Tropic.fork q12 47 (fun h => q39) fun h => q40))))) }
   have q42 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) (Tropic.Op.subRow q12 q4 q6)
   have q43 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q41 3 q17 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 5 q15 55 rfl rfl) (Tropic.Op.subRow q12 q15 q16)
   have q44 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q42) _ q43
   have q45 := Tropic.spot_intro q12 q41 8 (Tropic.Step.zero q12) 55 rfl rfl
   have q46 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q41 7 q19 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 6 q18 55 rfl rfl) _ _ q45 (Tropic.Op.negRow q12 q18)
   have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q18 _ (@Tropic.spot_intro q12 q41 6 q18 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q6 _
     (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) (@Tropic.Op.subRow q12 q6 q4))) _ q46
   have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q21 _ (@Tropic.spot_intro q12 q41 9 q21 55 rfl rfl) q19 _ (Tropic.spot_intro q12 q41 7 q19 55 rfl rfl) q20 _
     (@Tropic.spot_intro q12 q41 10 q20 55 rfl rfl) (@Tropic.Op.subRow q12 q20 q19))) _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q22 _ (@Tropic.spot_intro q12 q41 11 q22 55 rfl rfl) q13 _
     (@Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ q45 (@Tropic.Op.negRow q12 q13)))
   have q49 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q41 13 q24 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 11 q22 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 14 q23 55 rfl rfl) (Tropic.Op.subRow q12 q23 q22)
   have q50 := Tropic.Lin.rzPlus _ _ _ q49 _ (@Tropic.Lin.rzPlus q12 q41 _ (@Tropic.Lin.radd q12 q41 q23 _ (Tropic.spot_intro q12 q41 14 q23 55 rfl rfl) q15 _ (Tropic.spot_intro q12 q41 5 q15 55 rfl rfl) _ _
     (@Tropic.spot_intro q12 q41 15 _ 55 rfl rfl) rfl) _ (@Tropic.Lin.radd q12 q41 q25 _ (@Tropic.spot_intro q12 q41 16 q25 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 15 _ 55 rfl rfl) q20 _ (@Tropic.spot_intro q12 q41 10 q20 55 rfl rfl)
     (@Tropic.Op.subRow q12 q20 _)))
   have q51 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q44 _ q47) _ (Tropic.Lin.rzPlus _ _ _ q48 _ q50)
   let q53 := Tropic.Step.two q12
   have q54 := Tropic.spot_intro q12 q41 18 (Q 508500000) 55 rfl rfl
   have q57 := fun (q55 : Tropic.Good q12 false false q30) => @Iff.mp (0 < q30) (¬Tropic.Good q12 true true q30) (Tropic.Op.ltNot q12 (Tropic.Step.zero q12) q30) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q12 q30 true q55)
   have q58 := Tropic.Step.cmp_link q12 q28 q30 q26 (@And.right _ _ (@QS_cmp _)) q57
   let q63 := Tropic.Mag.join q12 q27 q30
   have q65 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl)
   have q66 := Tropic.Mag.ofUnit _ _ q63 _ (Tropic.Mag.negUnit _ _ _ q65)
   have q68 := Tropic.Mag.ofUnit _ _ q53 _ (Tropic.Mag.negUnit _ _ _ q65)
   have q71 := fun (q69 : Tropic.Good q12 false false q29) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q69)
   have q75 := @Iff.mp _ (¬Tropic.Cmp q12 q53 q30 q26) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q76 := Tropic.checked q12 q41 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 17)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 17)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 25))))) 55 rfl rfl
   have q78 := fun (q67 : Tropic.Cmp q12 q53 q29 q26) => have q72 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 20 q29 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) q67 q71 (Tropic.Mag.rootMark q12 q53) :);
     have q73 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q41 20 q29 55 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q68 _ q72) (@Tropic.checked q12 q41 _ 55 rfl rfl) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 25 q30 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@And.right _ _ (@QS_cmp _)) q57 q73 :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _
     (Tropic.spot_intro q12 q41 25 q30 55 rfl rfl) q75 q58 _ q74 q76 :); (Tropic.Mag.finish _ _ q77 :)
   have q79 := Tropic.Mag.weak _ _ _ q53 _ _ (Tropic.spot_intro q12 q41 20 q29 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 21 q28 55 rfl rfl) (Tropic.Step.cost_ub _ _ q78) q71 (Tropic.Mag.twoMark q12 q63)
   have q81 := Tropic.Lin.ofZero _ _ true q26 _ (@Tropic.Lin.rzPlus q12 q41 _ (@Tropic.Lin.rscale q12 q41 _ _ (@Tropic.spot_intro q12 q41 26 _ 55 rfl rfl) q26 _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) 1 2 (@Tropic.Op.castRow q12 2)) _
     (@Tropic.Lin.radd q12 q41 _ _ (@Tropic.spot_intro q12 q41 27 _ 55 rfl rfl) q28 _ (Tropic.spot_intro q12 q41 21 q28 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 26 _ 55 rfl rfl) (@Tropic.Op.subRow q12 _ q28)))
   have q83 := Tropic.spot_intro q12 q41 27 (Tropic.Op.sub q12 2 q28) 55 rfl rfl
   have q84 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 2 q28)) (Tropic.Op.leSub q12 2 q28) (Scale.two_le (QS 502900000))
   have q87 := fun (q80 : ¬Tropic.Promo q12 true q26 q28) => have q82 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 21 q28 55 rfl rfl) q80 :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 21))) q82 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 27))) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q83 q84) :);
     (Tropic.Lin.finish q12 q41 true q26 true (Tropic.Pack.spot (Nat.pow 55 17)) (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 26)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 17)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 27)) (Tropic.Pack.spot (Nat.pow 55 21))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 55 26))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 27))))) (Tropic.Lin.plus _ _ _ _ _ q81 _ q85) 1 (@Tropic.checked q12 q41 _ 55 rfl rfl)
        (Tropic.Step.pos_one q12) :)
   have q88 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q87)
   have q89 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q12 q63)
   have q90 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 21 q28 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q53 _ _ q88 q58) q89
   have q91 := Tropic.Mag.plus _ _ _ _ q66 _ (Tropic.Mag.plus _ _ _ _ q79 _ q90)
   have q92 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q41 20 q29 55 rfl rfl) _ q91 (@Tropic.checked q12 q41 _ 55 rfl rfl)
   have q94 := @Sigma.mild _ (Concert.finite p) _ _ _ (Concert.size p) mv mw
   have q97 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q13 _ (@Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q2 _ (@Tropic.spot_intro q12 q41 36 q2 55 rfl rfl) q5 _
     (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) (@Tropic.Op.subRow q12 q5 q2))) _ (@Tropic.Lin.radd q12 q41 q36 _ (@Tropic.spot_intro q12 q41 35 q36 55 rfl rfl) q2 _ (@Tropic.spot_intro q12 q41 36 q2 55 rfl rfl) _ _
     (@Tropic.spot_intro q12 q41 38 _ 55 rfl rfl) (@Tropic.Op.subRow q12 _ q2))
   have q98 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q41 _ _ (@Tropic.spot_intro q12 q41 38 _ 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 40 _ 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 41 _ 55 rfl rfl) rfl) _
     (@Tropic.Lin.rzPlus q12 q41 _ (@Tropic.Lin.radd q12 q41 _ _ (@Tropic.spot_intro q12 q41 42 _ 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 41 _ 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) (@Tropic.Op.subRow q12 q4 _)) _
     (@Tropic.Lin.radd q12 q41 _ _ (@Tropic.spot_intro q12 q41 43 _ 55 rfl rfl) q27 _ (@Tropic.spot_intro q12 q41 19 q27 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 40 _ 55 rfl rfl) (@Tropic.Op.subRow q12 _ q27)))
   have q99 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q97 _ q98)
   have q103 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q41 _ q43) _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q18 _ (Tropic.spot_intro q12 q41 6 q18 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q6 _
     (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) (@Tropic.Op.subRow q12 q6 q4)))
   have q104 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q6 _ (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) q7 _
     (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) rfl)) _ q103
   have q105 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q41 32 q34 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 6 q18 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 10 q20 55 rfl rfl) (Tropic.Op.subRow q12 q20 q18)
   have q106 := Tropic.Lin.rzPlus _ _ _ q105 _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q35 _ (@Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q13 _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q23 _
     (Tropic.spot_intro q12 q41 14 q23 55 rfl rfl) (@Tropic.Op.subRow q12 q23 q13)))
   have q107 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q23 _ (Tropic.spot_intro q12 q41 14 q23 55 rfl rfl) q15 _ (Tropic.spot_intro q12 q41 5 q15 55 rfl rfl) _ _
     (@Tropic.spot_intro q12 q41 15 _ 55 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q25 _ (@Tropic.spot_intro q12 q41 16 q25 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 15 _ 55 rfl rfl) q20 _
     (Tropic.spot_intro q12 q41 10 q20 55 rfl rfl) (@Tropic.Op.subRow q12 q20 _)))
   have q108 := Tropic.Lin.rzPlus _ _ _ q104 _ (Tropic.Lin.rzPlus _ _ _ q106 _ q107)
   have q113 := @Nat.le_of_ble_eq_true (Nat.succ 502950000) 508500000 rfl
   have q114 := @Iff.mp _ (¬Tropic.Cmp q12 q27 (Q 508500000) q26) (@Iff.refl _) (Q_gap q113)
   have q115 := Tropic.Mag.ofInv _ _ _ _ q54 _ _ (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q114)
   have q116 := Tropic.Mag.ofUnit _ _ q63 _ (Tropic.Mag.negUnit _ _ _ q115)
   have q117 := Tropic.Mag.strong _ _ q63 _ _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ q54 q114 q58
   have q118 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q116 2) _ q117
   have q129 := Tropic.checked q12 q41 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 55 17)) 3) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 22)) (Tropic.Pack.spot (Nat.pow 55 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 23)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 18)) (Tropic.Pack.spot
     (Nat.pow 55 4)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 4)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 22)))))))) 55 rfl rfl
   have q131 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q12 q63)
   have q132 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q41 24 _ 55 rfl rfl) q131
   have q133 := @Nat.le_of_ble_eq_true (Nat.succ 502900000) 502950000 rfl
   have q134 := @Iff.mp _ (¬Tropic.Cmp q12 q30 q27 q26) (@Iff.refl _) (Q_gap q133)
   have q135 := Tropic.Mag.weak _ _ _ q53 _ _ (Tropic.spot_intro q12 q41 19 q27 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 24 _ 55 rfl rfl) (Tropic.Step.cost_lb q12 q27) (Tropic.Step.cmp_z _ _ _ _ q134) (Tropic.Mag.twoMark q12 q63)
   have q136 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q63 _ q65) _ (Tropic.Mag.plus _ _ _ _ q132 _ q135)
   have q137 := Tropic.checked q12 q41 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 17)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 17)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 24))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 19))))))) 55 rfl rfl
   have q138 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 19 q27 55 rfl rfl) q134 q58 _ q136 q137
   have q144 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q41 _ _ (@Tropic.spot_intro q12 q41 28 _ 55 rfl rfl) q14 _ (@Tropic.spot_intro q12 q41 29 q14 55 rfl rfl) _ _ q45 (@Tropic.Op.negRow q12 q14)) _ (@Tropic.Lin.rzNeg q12 q41 _
     (@Tropic.Lin.radd q12 q41 q32 _ (@Tropic.spot_intro q12 q41 30 q32 55 rfl rfl) q14 _ (@Tropic.spot_intro q12 q41 29 q14 55 rfl rfl) q15 _ (Tropic.spot_intro q12 q41 5 q15 55 rfl rfl) (@Tropic.Op.subRow q12 q15 q14)))
   have q145 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q33 _ (@Tropic.spot_intro q12 q41 31 q33 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 28 _ 55 rfl rfl) q15 _
     (Tropic.spot_intro q12 q41 5 q15 55 rfl rfl) (@Tropic.Op.subRow q12 q15 _))) _ (@Tropic.Lin.rzTimes q12 q41 _ q43 2)
   have q146 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzPlus _ _ _ q144 _ q145)
   have q147 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q12)
   have q148 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ q45 (Tropic.Step.of_zero _ _ false q147)
   have q149 := Tropic.Lin.plus _ _ _ _ _ q146 (Tropic.Pack.spot (Nat.pow 55 8)) q148
   have q150 := Tropic.Lin.ofGood _ _ true q17 false _ _ (Tropic.spot_intro q12 q41 30 q32 55 rfl rfl) (@Tropic.Op.maxX q12 q14 _)
   have q151 := Tropic.Lin.ofGood _ _ true q17 false _ _ (Tropic.spot_intro q12 q41 31 q33 55 rfl rfl) (@Tropic.Op.maxY q12 q14 _)
   have q172 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 q41 _ q42 2) _ (@Tropic.Lin.rzTimes q12 q41 _ (@Tropic.Lin.radd q12 q41 q18 _ (Tropic.spot_intro q12 q41 6 q18 55 rfl rfl) q4 _
     (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q6 _ (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) (@Tropic.Op.subRow q12 q6 q4)) 2)
   have q173 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q41 _ q46) _ (@Tropic.Lin.rzPlus q12 q41 _ (@Tropic.Lin.rzNeg q12 q41 _ q105) _ (@Tropic.Lin.radd q12 q41 q21 _ (@Tropic.spot_intro q12 q41 9 q21 55 rfl rfl) q19 _
     (Tropic.spot_intro q12 q41 7 q19 55 rfl rfl) q20 _ (Tropic.spot_intro q12 q41 10 q20 55 rfl rfl) (@Tropic.Op.subRow q12 q20 q19)))
   have q174 := Tropic.Lin.ofZero _ _ true q34 _ (Tropic.Lin.rzPlus _ _ _ q172 _ q173)
   have q175 := Tropic.Lin.ofGood _ _ _ q34 _ _ _ q45 (Tropic.Step.of_zero _ _ true q147)
   have q176 := Tropic.Lin.plus _ _ _ _ _ q174 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))) q175
   have q198 := Tropic.Mag.ofUnit _ _ q28 _ q65
   have q209 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q35 _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q13 _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q23 _
     (Tropic.spot_intro q12 q41 14 q23 55 rfl rfl) (@Tropic.Op.subRow q12 q23 q13))) _ q49
   have q210 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q22 _ (Tropic.spot_intro q12 q41 11 q22 55 rfl rfl) q13 _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ q45
     (@Tropic.Op.negRow q12 q13))) _ q209
   have q211 := Tropic.Lin.ofGood _ _ _ q35 _ _ _ q45 (Tropic.Step.of_zero _ _ true q147)
   have q212 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q35 _ q210) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))) q211
   let q225 := Tropic.Mag.join q12 q27 q28
   have q230 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q12 q225)
   have q232 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q12 q225)
   have q233 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q41 24 _ 55 rfl rfl) q232
   have q236 := Tropic.Mag.strong _ _ q27 _ _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 19 q27 55 rfl rfl) q134 q58
   have q251 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 14 q23 55 rfl rfl) (Tropic.Op.subRow q12 q23 q13)
   have q252 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q13 _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q2 _ (@Tropic.spot_intro q12 q41 36 q2 55 rfl rfl) q5 _
     (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) (@Tropic.Op.subRow q12 q5 q2))) _ q251
   have q253 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q41 _ q105) _ q252
   have q254 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q41 _ q43 _ (@Tropic.Lin.radd q12 q41 q18 _ (Tropic.spot_intro q12 q41 6 q18 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q6 _
     (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) (@Tropic.Op.subRow q12 q6 q4))) _ q253
   have q255 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q41 q23 _ (Tropic.spot_intro q12 q41 14 q23 55 rfl rfl) q15 _ (Tropic.spot_intro q12 q41 5 q15 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 15 _ 55 rfl rfl) rfl) _
     (@Tropic.Lin.rzPlus q12 q41 _ (@Tropic.Lin.radd q12 q41 q25 _ (Tropic.spot_intro q12 q41 16 q25 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 15 _ 55 rfl rfl) q20 _ (Tropic.spot_intro q12 q41 10 q20 55 rfl rfl)
     (@Tropic.Op.subRow q12 q20 _)) _ (@Tropic.Lin.radd q12 q41 q36 _ (@Tropic.spot_intro q12 q41 35 q36 55 rfl rfl) q2 _ (@Tropic.spot_intro q12 q41 36 q2 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 38 _ 55 rfl rfl)
     (@Tropic.Op.subRow q12 _ q2)))
   have q256 := Tropic.Lin.rzPlus _ _ _ q254 _ (Tropic.Lin.rzPlus _ _ _ q255 _ q98)
   have q257 := Tropic.Lin.ofGood _ _ true q25 false _ _ (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) (@And.left _ _ (@Normal.htail_bounds q5 a))
   have q258 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q256) (Tropic.Pack.spot (Nat.pow 55 1)) q257
   have q274 := @Iff.mp _ (Tropic.Good q12 true true q17) (Tropic.Op.leSub q12 q15 q16) (finds ma)
   have q275 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q12 q41 3 q17 55 rfl rfl) q274
   have q278 := Tropic.Lin.ofGood _ _ true q25 false _ _ (Tropic.spot_intro q12 q41 32 q34 55 rfl rfl) (Tropic.Op.maxX q12 q18 q19)
   have q303 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 q41 _ (@Tropic.Lin.radd q12 q41 q13 _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q2 _ (@Tropic.spot_intro q12 q41 36 q2 55 rfl rfl) q5 _
     (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) (@Tropic.Op.subRow q12 q5 q2)) 2) _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 _ _ (@Tropic.spot_intro q12 q41 37 _ 55 rfl rfl) q2 _
     (@Tropic.spot_intro q12 q41 36 q2 55 rfl rfl) _ _ q45 (@Tropic.Op.negRow q12 q2)))
   have q304 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q36 _ (Tropic.spot_intro q12 q41 35 q36 55 rfl rfl) q2 _ (@Tropic.spot_intro q12 q41 36 q2 55 rfl rfl) _ _
     (@Tropic.spot_intro q12 q41 38 _ 55 rfl rfl) (@Tropic.Op.subRow q12 _ q2))) _ (@Tropic.Lin.radd q12 q41 q37 _ (@Tropic.spot_intro q12 q41 39 q37 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 37 _ 55 rfl rfl) _ _
     (@Tropic.spot_intro q12 q41 38 _ 55 rfl rfl) (@Tropic.Op.subRow q12 _ _))
   have q305 := Tropic.Lin.ofZero _ _ true q36 _ (Tropic.Lin.rzPlus _ _ _ q303 _ q304)
   have q306 := Tropic.Lin.ofGood _ _ _ q36 _ _ _ q45 (Tropic.Step.of_zero _ _ true q147)
   have q307 := Tropic.Lin.plus _ _ _ _ _ q305 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))) q306
   have q350 := Tropic.spot_intro q12 q41 42 (Tropic.Op.sub q12 q4 (|q2| + |q3|)) 55 rfl rfl
   have q351 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 q4 (|q2| + |q3|))) (@Tropic.Op.leSub q12 q4 _) (@And.right _ _ (@Normal.htail_bounds q2 q3))
   have q353 := Tropic.spot_intro q12 q41 43 (Tropic.Op.sub q12 |q3| q27) 55 rfl rfl
   have q354 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 |q3| q27)) (Tropic.Op.leSub q12 (|q3|) q27) (note_range (find a))
   have q384 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 36 q2 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) (Tropic.Op.subRow q12 q5 q2)
   have q385 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 _ _ (@Tropic.spot_intro q12 q41 37 _ 55 rfl rfl) q2 _ (Tropic.spot_intro q12 q41 36 q2 55 rfl rfl) _ _ q45 (@Tropic.Op.negRow q12 q2))) _
     (@Tropic.Lin.radd q12 q41 q37 _ (Tropic.spot_intro q12 q41 39 q37 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 37 _ 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 38 _ 55 rfl rfl) (@Tropic.Op.subRow q12 _ _))
   have q386 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q384 _ q385) _ q98
   have q387 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q45 (Tropic.Step.of_zero _ _ true q147)
   have q388 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q386) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))) q387
   have q430 := Tropic.checked q12 q41 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 17)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 22)) (Tropic.Pack.spot (Nat.pow 55 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 17)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 18)) (Tropic.Pack.spot (Nat.pow 55 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 0))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 34)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 22)))))))) 55 rfl rfl
   have q435 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q12 q41 3 q17 55 rfl rfl) q274
   have q438 := Tropic.Lin.ofGood _ _ true q8 false _ _ (Tropic.spot_intro q12 q41 9 q21 55 rfl rfl) (Tropic.Op.maxY q12 q18 q19)
   have q443 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q21 _ (Tropic.spot_intro q12 q41 9 q21 55 rfl rfl) q19 _ (Tropic.spot_intro q12 q41 7 q19 55 rfl rfl) q20 _
     (Tropic.spot_intro q12 q41 10 q20 55 rfl rfl) (@Tropic.Op.subRow q12 q20 q19))) _ q251
   have q444 := Tropic.Lin.rzPlus _ _ _ q443 _ (@Tropic.Lin.rzPlus q12 q41 _ (@Tropic.Lin.radd q12 q41 q23 _ (Tropic.spot_intro q12 q41 14 q23 55 rfl rfl) q15 _ (Tropic.spot_intro q12 q41 5 q15 55 rfl rfl) _ _
     (@Tropic.spot_intro q12 q41 15 _ 55 rfl rfl) rfl) _ (@Tropic.Lin.radd q12 q41 q25 _ (Tropic.spot_intro q12 q41 16 q25 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 15 _ 55 rfl rfl) q20 _ (Tropic.spot_intro q12 q41 10 q20 55 rfl rfl)
     (@Tropic.Op.subRow q12 q20 _)))
   have q445 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q44 _ q47) _ q444
   have q446 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ q45 (Tropic.Step.of_zero _ _ false q147)
   have q447 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q445) (Tropic.Pack.spot (Nat.pow 55 8)) q446
   have q457 := Tropic.Lin.rzPlus _ _ _ q42 _ (@Tropic.Lin.rzPlus q12 q41 _ q43 _ (@Tropic.Lin.radd q12 q41 q18 _ (Tropic.spot_intro q12 q41 6 q18 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q6 _
     (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) (@Tropic.Op.subRow q12 q6 q4)))
   have q458 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q41 _ (@Tropic.Lin.rzNeg q12 q41 _ q105) _ q251) _ (@Tropic.Lin.rzPlus q12 q41 _ (@Tropic.Lin.radd q12 q41 q23 _ (Tropic.spot_intro q12 q41 14 q23 55 rfl rfl) q15 _
     (Tropic.spot_intro q12 q41 5 q15 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 15 _ 55 rfl rfl) rfl) _ (@Tropic.Lin.radd q12 q41 q25 _ (Tropic.spot_intro q12 q41 16 q25 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 15 _ 55 rfl rfl) q20 _
     (Tropic.spot_intro q12 q41 10 q20 55 rfl rfl) (@Tropic.Op.subRow q12 q20 _)))
   have q459 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q457 _ q458)
   have q460 := Tropic.Lin.ofGood _ _ true q8 false _ _ (Tropic.spot_intro q12 q41 32 q34 55 rfl rfl) (Tropic.Op.maxX q12 q18 q19)
   have q465 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q41 _ q42 _ q43) _ (@Tropic.Lin.rzPlus q12 q41 _ (@Tropic.Lin.radd q12 q41 q18 _ (Tropic.spot_intro q12 q41 6 q18 55 rfl rfl) q4 _
     (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q6 _ (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) (@Tropic.Op.subRow q12 q6 q4)) _ (@Tropic.Lin.rzNeg q12 q41 _ q105))
   have q466 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q22 _ (Tropic.spot_intro q12 q41 11 q22 55 rfl rfl) q13 _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ q45
     (@Tropic.Op.negRow q12 q13))) _ q49
   have q467 := Tropic.Lin.rzPlus _ _ _ q466 _ (@Tropic.Lin.rzPlus q12 q41 _ (@Tropic.Lin.radd q12 q41 q23 _ (Tropic.spot_intro q12 q41 14 q23 55 rfl rfl) q15 _ (Tropic.spot_intro q12 q41 5 q15 55 rfl rfl) _ _
     (@Tropic.spot_intro q12 q41 15 _ 55 rfl rfl) rfl) _ (@Tropic.Lin.radd q12 q41 q25 _ (Tropic.spot_intro q12 q41 16 q25 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 15 _ 55 rfl rfl) q20 _ (Tropic.spot_intro q12 q41 10 q20 55 rfl rfl)
     (@Tropic.Op.subRow q12 q20 _)))
   have q468 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q465 _ q467)
   have q469 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ q45 (Tropic.Step.of_zero _ _ true q147)
   have q470 := Tropic.Lin.plus _ _ _ _ _ q468 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))) q469
   have q482 := @Iff.mp _ (Tropic.Good q12 true true q25) (@Tropic.Op.leSub q12 q20 _) (Normal.htail_lip q5 a q2 q3)
   have q483 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q12 q41 16 q25 55 rfl rfl) q482
   have q489 := Tropic.Lin.ofGood _ _ true q6 false _ _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) (@And.left _ _ (@Normal.htail_bounds q2 q3))
   have q505 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q45 (Tropic.Step.of_zero _ _ false q147)
   have q506 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q41 _ q4 _ (@Tropic.Lin.rzPlus q12 q41 _ (@Tropic.Lin.rzPlus q12 q41 _ q43 _ q47) _ q444)) (Tropic.Pack.spot (Nat.pow 55 8)) q505
   have q508 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q41 29 q14 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 45 q3 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 44 a 55 rfl rfl) (Tropic.Op.subRow q12 a q3)
   have q509 := Tropic.Lin.rzPlus _ _ _ q508 _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q32 _ (Tropic.spot_intro q12 q41 30 q32 55 rfl rfl) q14 _ (Tropic.spot_intro q12 q41 29 q14 55 rfl rfl) q15 _
     (Tropic.spot_intro q12 q41 5 q15 55 rfl rfl) (@Tropic.Op.subRow q12 q15 q14)))
   have q510 := Tropic.Lin.rzPlus _ _ _ q509 _ (@Tropic.Lin.rzPlus q12 q41 _ q43 _ (@Tropic.Lin.rzNeg q12 q41 _ q384))
   have q511 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q41 q36 _ (Tropic.spot_intro q12 q41 35 q36 55 rfl rfl) q2 _ (Tropic.spot_intro q12 q41 36 q2 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 38 _ 55 rfl rfl)
     (@Tropic.Op.subRow q12 _ q2)) _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q39 _ (@Tropic.spot_intro q12 q41 47 q39 55 rfl rfl) q3 _ (Tropic.spot_intro q12 q41 45 q3 55 rfl rfl) _ _ q45 (@Tropic.Op.negRow q12 q3)))
   have q512 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q41 48 q40 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 47 q39 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 40 (|q3|) 55 rfl rfl) (Tropic.Op.subRow q12 (|q3|) q39)
   have q513 := Tropic.Lin.rzPlus _ _ _ q512 _ (@Tropic.Lin.rzPlus q12 q41 _ (@Tropic.Lin.radd q12 q41 _ _ (@Tropic.spot_intro q12 q41 38 _ 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 40 (|q3|) 55 rfl rfl) _ _
     (@Tropic.spot_intro q12 q41 41 _ 55 rfl rfl) rfl) _ (@Tropic.Lin.radd q12 q41 _ _ q350 _ _ (@Tropic.spot_intro q12 q41 41 _ 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) (@Tropic.Op.subRow q12 q4 _)))
   have q514 := Tropic.Lin.rzPlus _ _ _ q510 _ (Tropic.Lin.rzPlus _ _ _ q511 _ q513)
   have q515 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q514) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))) q387
   have q525 := @Iff.mp _ (¬Tropic.Cmp q12 q53 (Q 508500000) q26) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q526 := Tropic.checked q12 q41 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 17)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 22)) (Tropic.Pack.spot (Nat.pow 55 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 17)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 18)) (Tropic.Pack.spot (Nat.pow 55 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 0))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 34)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1))))))))) 55 rfl rfl
   have q581 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q18 _ (Tropic.spot_intro q12 q41 6 q18 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q6 _
     (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) (@Tropic.Op.subRow q12 q6 q4))) 2
   have q582 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 q41 _ (Tropic.Lin.rzNeg _ _ _ q42) 2) _ q581
   have q583 := Tropic.Lin.rzPlus _ _ _ q105 _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q21 _ (Tropic.spot_intro q12 q41 9 q21 55 rfl rfl) q19 _ (Tropic.spot_intro q12 q41 7 q19 55 rfl rfl) q20 _
     (Tropic.spot_intro q12 q41 10 q20 55 rfl rfl) (@Tropic.Op.subRow q12 q20 q19)))
   have q584 := Tropic.Lin.rzPlus _ _ _ q582 _ (Tropic.Lin.rzPlus _ _ _ q46 _ q583)
   have q585 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q584) (Tropic.Pack.spot (Nat.pow 55 8)) q446
   have q589 := fun (q587 : Tropic.Good q12 false false q16) => Tropic.Step.cmp_z _ _ _ _ q114 (@Iff.mp _ _ (@Tropic.Step.inv_good q12 _ q16 rfl _ _) q587)
   have q592 := Tropic.Lin.ofGood _ _ true q33 false _ _ (Tropic.spot_intro q12 q41 30 q32 55 rfl rfl) (@Tropic.Op.maxX q12 q14 _)
   have q595 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro q12 q41 3 q17 55 rfl rfl) q274
   have q596 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))) q595 2
   have q598 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ q45 (Tropic.Step.of_zero _ _ false q147)
   have q599 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q41 _ q33 _ (Tropic.Lin.rzPlus _ _ _ q144 _ q145)) (Tropic.Pack.spot (Nat.pow 55 8)) q598
   have q602 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q41 30 q32 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 29 q14 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 5 q15 55 rfl rfl) (Tropic.Op.subRow q12 q15 q14)
   have q603 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 _ _ (@Tropic.spot_intro q12 q41 28 _ 55 rfl rfl) q14 _ (Tropic.spot_intro q12 q41 29 q14 55 rfl rfl) _ _ q45 (@Tropic.Op.negRow q12 q14))) _ q602
   have q604 := Tropic.Lin.rzPlus _ _ _ q603 _ (@Tropic.Lin.rzPlus q12 q41 _ (@Tropic.Lin.radd q12 q41 q33 _ (Tropic.spot_intro q12 q41 31 q33 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 28 _ 55 rfl rfl) q15 _
     (Tropic.spot_intro q12 q41 5 q15 55 rfl rfl) (@Tropic.Op.subRow q12 q15 _)) _ (@Tropic.Lin.rzPlus q12 q41 _ q46 _ (@Tropic.Lin.rzNeg q12 q41 _ q105)))
   have q605 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q22 _ (Tropic.spot_intro q12 q41 11 q22 55 rfl rfl) q13 _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ q45 (@Tropic.Op.negRow q12 q13))) 2
   have q606 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q21 _ (Tropic.spot_intro q12 q41 9 q21 55 rfl rfl) q19 _ (Tropic.spot_intro q12 q41 7 q19 55 rfl rfl) q20 _
     (Tropic.spot_intro q12 q41 10 q20 55 rfl rfl) (@Tropic.Op.subRow q12 q20 q19))) _ q605
   have q607 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 q41 _ (@Tropic.Lin.radd q12 q41 q23 _ (Tropic.spot_intro q12 q41 14 q23 55 rfl rfl) q15 _ (Tropic.spot_intro q12 q41 5 q15 55 rfl rfl) _ _
     (@Tropic.spot_intro q12 q41 15 _ 55 rfl rfl) rfl) 2) _ (@Tropic.Lin.rzTimes q12 q41 _ (@Tropic.Lin.radd q12 q41 q25 _ (Tropic.spot_intro q12 q41 16 q25 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 15 _ 55 rfl rfl) q20 _
     (Tropic.spot_intro q12 q41 10 q20 55 rfl rfl) (@Tropic.Op.subRow q12 q20 _)) 2)
   have q608 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 q41 _ q49 2) _ q607
   have q609 := Tropic.Lin.rzPlus _ _ _ q604 _ (Tropic.Lin.rzPlus _ _ _ q606 _ q608)
   have q610 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))) q175 2
   have q611 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q34 _ q609) _ q610
   have q614 := Tropic.Lin.ofGood _ _ true q32 false _ _ (Tropic.spot_intro q12 q41 31 q33 55 rfl rfl) (@Tropic.Op.maxY q12 q14 _)
   have q617 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ (Tropic.spot_intro q12 q41 3 q17 55 rfl rfl) q274
   have q618 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))) q617 2
   have q620 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ q45 (Tropic.Step.of_zero _ _ false q147)
   have q621 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q41 _ q32 _ (Tropic.Lin.rzPlus _ _ _ q144 _ q145)) (Tropic.Pack.spot (Nat.pow 55 8)) q620
   have q637 := Tropic.Lin.ofGood _ _ true q34 false _ _ (Tropic.spot_intro q12 q41 9 q21 55 rfl rfl) (Tropic.Op.maxY q12 q18 q19)
   have q676 := Tropic.Lin.ofGood _ _ _ q34 _ _ _ (Tropic.spot_intro q12 q41 16 q25 55 rfl rfl) q482
   have q677 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16))) q676 2
   have q730 := Tropic.Lin.rzPlus _ _ _ q384 _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 _ _ (@Tropic.spot_intro q12 q41 37 _ 55 rfl rfl) q2 _ (Tropic.spot_intro q12 q41 36 q2 55 rfl rfl) _ _ q45 (@Tropic.Op.negRow q12 q2)))
   have q731 := Tropic.Lin.rzPlus _ _ _ q509 _ (Tropic.Lin.rzPlus _ _ _ q43 _ q730)
   have q732 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q41 q37 _ (Tropic.spot_intro q12 q41 39 q37 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 37 _ 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 38 _ 55 rfl rfl)
     (@Tropic.Op.subRow q12 _ _)) _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q39 _ (Tropic.spot_intro q12 q41 47 q39 55 rfl rfl) q3 _ (Tropic.spot_intro q12 q41 45 q3 55 rfl rfl) _ _ q45 (@Tropic.Op.negRow q12 q3)))
   have q733 := Tropic.Lin.rzPlus _ _ _ q731 _ (Tropic.Lin.rzPlus _ _ _ q732 _ q513)
   have q734 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))) q387 2
   have q735 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q733) _ q734
   have q751 := Tropic.Lin.ofGood _ _ true q4 false _ _ (Tropic.spot_intro q12 q41 30 q32 55 rfl rfl) (@Tropic.Op.maxX q12 q14 _)
   have q776 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzPlus q12 q41 _ (@Tropic.Lin.radd q12 q41 q22 _ (Tropic.spot_intro q12 q41 11 q22 55 rfl rfl) q13 _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ q45
     (@Tropic.Op.negRow q12 q13)) _ (@Tropic.Lin.rzPlus q12 q41 _ q251 _ (@Tropic.Lin.rzNeg q12 q41 _ q49)))
   have q777 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ q45 (Tropic.Step.of_zero _ _ false q147)
   have q778 := Tropic.Lin.plus _ _ _ _ _ q776 (Tropic.Pack.spot (Nat.pow 55 8)) q777
   have q780 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q12 q41 13 q24 55 rfl rfl) (Tropic.Op.maxY q12 q13 q22)
   have q920 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q12 q41 3 q17 55 rfl rfl) q274
   have q932 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q41 q36 _ (Tropic.spot_intro q12 q41 35 q36 55 rfl rfl) q2 _ (Tropic.spot_intro q12 q41 36 q2 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 38 _ 55 rfl rfl)
     (@Tropic.Op.subRow q12 _ q2)) _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q37 _ (Tropic.spot_intro q12 q41 39 q37 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 37 _ 55 rfl rfl) _ _
     (@Tropic.spot_intro q12 q41 38 _ 55 rfl rfl) (@Tropic.Op.subRow q12 _ _)))
   have q933 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q41 _ (@Tropic.Lin.rzTimes q12 q41 _ (@Tropic.Lin.rzNeg q12 q41 _ q384) 2) _ (@Tropic.Lin.radd q12 q41 _ _ (@Tropic.spot_intro q12 q41 37 _ 55 rfl rfl) q2 _
     (Tropic.spot_intro q12 q41 36 q2 55 rfl rfl) _ _ q45 (@Tropic.Op.negRow q12 q2))) _ q932
   have q934 := Tropic.Lin.ofGood _ _ _ q37 _ _ _ q45 (Tropic.Step.of_zero _ _ false q147)
   have q935 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q37 _ q933) (Tropic.Pack.spot (Nat.pow 55 8)) q934
   have q968 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q33 _ (Tropic.spot_intro q12 q41 31 q33 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 28 _ 55 rfl rfl) q15 _
     (Tropic.spot_intro q12 q41 5 q15 55 rfl rfl) (@Tropic.Op.subRow q12 q15 _))) _ q43
   have q969 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q41 _ (@Tropic.Lin.rzNeg q12 q41 _ q508) _ (@Tropic.Lin.radd q12 q41 _ _ (@Tropic.spot_intro q12 q41 28 _ 55 rfl rfl) q14 _
     (Tropic.spot_intro q12 q41 29 q14 55 rfl rfl) _ _ q45 (@Tropic.Op.negRow q12 q14))) _ q968
   have q970 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q41 46 q38 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 45 q3 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 40 (|q3|) 55 rfl rfl) (Tropic.Op.subRow q12 (|q3|) q3)
   have q971 := Tropic.Lin.rzPlus _ _ _ q970 _ (@Tropic.Lin.rzPlus q12 q41 _ (@Tropic.Lin.radd q12 q41 _ _ (@Tropic.spot_intro q12 q41 38 _ 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 40 (|q3|) 55 rfl rfl) _ _
     (@Tropic.spot_intro q12 q41 41 _ 55 rfl rfl) rfl) _ (@Tropic.Lin.radd q12 q41 _ _ q350 _ _ (@Tropic.spot_intro q12 q41 41 _ 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) (@Tropic.Op.subRow q12 q4 _)))
   have q972 := Tropic.Lin.rzPlus _ _ _ q969 _ (Tropic.Lin.rzPlus _ _ _ q97 _ q971)
   have q973 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q972) (Tropic.Pack.spot (Nat.pow 55 8)) q505
   have q982 := Tropic.Lin.ofGood _ _ true q4 false _ _ (Tropic.spot_intro q12 q41 31 q33 55 rfl rfl) (@Tropic.Op.maxY q12 q14 _)
   have q1235 := Tropic.Lin.ofGood _ _ true q4 false _ _ (Tropic.spot_intro q12 q41 9 q21 55 rfl rfl) (Tropic.Op.maxY q12 q18 q19)
   have q1236 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))) q920 (Tropic.Pack.spot (Nat.pow 55 9)) q1235
   have q1238 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q12 q41 16 q25 55 rfl rfl) q482
   have q1265 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q41 _ q4 _ (@Tropic.Lin.rzPlus q12 q41 _ (@Tropic.Lin.rzPlus q12 q41 _ q581 _ q46) _ q583)) (Tropic.Pack.spot (Nat.pow 55 8)) q505
   have q1276 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q41 _ q8 _ (Tropic.Lin.rzPlus _ _ _ q172 _ q173)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))) q469
   have q1365 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ q45 (Tropic.Step.of_zero _ _ false q147)
   have q1366 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q41 _ q21 _ q584) (Tropic.Pack.spot (Nat.pow 55 8)) q1365
   have q1374 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 q41 _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q6 _ (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) q7 _
     (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) rfl)) 2) _ q581
   have q1375 := Tropic.Lin.rzPlus _ _ _ q1374 _ (Tropic.Lin.rzPlus _ _ _ q46 _ q583)
   have q1376 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q1375) (Tropic.Pack.spot (Nat.pow 55 8)) (Tropic.Lin.ofGood _ _ false q7 false _ _ q45 rfl)
   have q1428 := Tropic.checked q12 q41 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0))
     (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1))))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10)))))))) (Tropic.Pack.spot (Nat.pow 55 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 32)))
     (Tropic.Pack.spot (Nat.pow 55 9)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 0))) 2))) 55 rfl rfl
   have q1473 := @Iff.mp _ (¬Tropic.Cmp q12 q28 q26 q13) (@Iff.refl _) s
   have q1474 := Tropic.checked q12 q41 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 17))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 22)) (Tropic.Pack.spot (Nat.pow 55 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 23)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12))))
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 0)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 32)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 22)))))))) 55 rfl rfl
   have q1476 := fun (q1 : ¬Scale.Tiny precision q9) => have q60 := (fun (q59 : ¬Tropic.Cmp q12 q28 q26 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q59) :); have q61 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q60) q58 :);
     have q62 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 23 q9 55 rfl rfl) rfl q61 :); have q64 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q12 q41 _ _ (@Tropic.Mag.ofOne q12 q41 _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl))) _ (Tropic.Mag.ofUnit _ _ q63 _ q62) :); have q93 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 23 q9 55 rfl rfl) (Classical.byContradiction q60) q58 q92 :); have q121 := (fun (q119 : Tropic.Good q12 false false q8) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q60) q58 (Tropic.Step.prod_right q12 q7 q8 q9 rfl q119) :); have q125 := (fun (q123 : Tropic.Good q12 false false q7) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q60) q58
     (Tropic.Step.prod_left q12 q7 q8 q9 rfl q123) :); have q196 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 23 q9 55 rfl rfl) (Classical.byContradiction q60) q58
     (Tropic.Mag.rootMark q12 q28) :); have q197 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q41 q28 _ q62) _ q196 :); have q206 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q12 q41 _ q28 q26 _
     (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) q9 _ (Tropic.spot_intro q12 q41 23 q9 55 rfl rfl) (Classical.byContradiction q60) q58 (@Tropic.Mag.rightMark q12 _ q27 q28 (@Tropic.Mag.rootMark q12 _))) _ (@Tropic.Mag.ofUnit q12 q41 _ _
     (Tropic.Mag.negUnit _ _ _ q115)) :); have q207 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 _ _ (@Tropic.Mag.ofUnit q12 q41 _ _ q65) _ (@Tropic.Mag.ofUnit q12 q41 _ _ q62)) _ q206 :); have q231 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 23 q9 55 rfl rfl) (Classical.byContradiction q60) q58 q230 :); have q234 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q41 q225 _ q62) _
     (Tropic.Mag.plus _ _ _ _ q231 _ q233) :); have q433 := (fun (q52 : Tropic.Cmp q12 q53 q8 q16) => have q122 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) _ _
     (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) q52 q121 (Tropic.Mag.twoMark q12 q63) :); have q140 := (fun (q112 : Tropic.Cmp q12 q53 q7 q16) => have q126 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) _ _
     (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) q112 q125 (Tropic.Mag.twoMark q12 q63) :); have q127 := (Tropic.Mag.plus _ _ _ _ q118 _ (Tropic.Mag.plus _ _ _ _ q122 _ q126) :); have q128 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q12 q41 q63 _ (@Tropic.Mag.times q12 q41 q63 _ (@Tropic.Mag.ofUnit q12 q41 q63 _ q65) 3) _ (@Tropic.Mag.plus q12 q41 q63 _ (Tropic.Mag.ofUnit _ _ q63 _ q62) _ q93)) _ q127 :);
     have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ q54 q114 q58 _ q128 q129 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q130 q138) :) :);
     have q141 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) q140 :); have q167 := (fun (q142 : Tropic.Cmp q12 q53 q7 q17) => have q158 := (fun (q156 : Tropic.Good q12 true false q17) =>
     have q157 := (Tropic.Step.sign_zero _ _ q156 (@Iff.mp _ _ (@Tropic.Op.leSub q12 q15 q16) (@finds a ma)) :); (Tropic.Step.cmp_link _ _ _ _ q142 q125 q157 :) :); have q160 := (fun (q143 : ¬Tropic.Cmp q12 q53 q17 q16) =>
     have q152 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) q143 :); have q153 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) q152 2 :);
     have q154 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 31)) q151 _ q153 :); have q155 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 30)) q150 _ q154 :); (Tropic.Lin.finish q12 q41 true q17 false
     (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.spot_intro q12 q41 3 q17 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 28))
     (Tropic.Pack.spot (Nat.pow 55 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 30)) (Tropic.Pack.spot (Nat.pow 55 29))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 31)) (Tropic.Pack.spot (Nat.pow 55 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5)))))
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5)))) 2))) (Tropic.Pack.spot (Nat.pow 55 8))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 30)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 31)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q149 _ q155) 1
     (@Tropic.checked q12 q41 _ 55 rfl rfl) q158 :) :); have q161 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 3 q17 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) (Classical.byContradiction q160)
     (Tropic.Step.cmp_link _ _ _ _ q142 q125) (Tropic.Mag.twoMark q12 q63) :); have q162 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 3 q17 55 rfl rfl) q142 q125
     (Tropic.Mag.twoMark q12 q63) :); have q163 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q63 _ q117 _ q122) _ (Tropic.Mag.plus _ _ _ _ q161 _ q162) :); have q164 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q63 _
     (@Tropic.Mag.plus q12 q41 q63 _ (@Tropic.Mag.times q12 q41 q63 _ (Tropic.Mag.ofUnit _ _ q63 _ q65) 3) _ (Tropic.Mag.ofUnit _ _ q63 _ q62)) _ (@Tropic.Mag.plus q12 q41 q63 _ q93 _ (Tropic.Mag.times _ _ _ _ q116 2))) _ q163 :);
     have q165 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ q54 q114 q58 _ q164 (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q165 q138) :) :);
     have q168 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q41 3 q17 55 rfl rfl) q167 :); have q169 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 4)) q141 (Tropic.Pack.spot (Nat.pow 55 3)) q168 :);
     have q193 := (fun (q170 : Tropic.Cmp q12 q53 q7 q34) => have q179 := (Tropic.Op.maxComp q12 q18 q19 (Tropic.Step.cmp_link _ _ _ _ q170 q125) :); have q180 := (Tropic.Lin.ofGood _ _ _ q34 _ _ _
     (Tropic.spot_intro q12 q41 9 q21 55 rfl rfl) (Tropic.Step.of_zero _ q21 true q179) :); have q184 := (fun (q182 : Tropic.Good q12 true true q34) => have q183 := (Tropic.Step.sign_zero _ q34 (Tropic.Op.maxX q12 q18 q19) q182 :);
     (Tropic.Step.cmp_link _ _ _ _ q170 q125 q183 :) :); have q186 := (fun (q171 : ¬Tropic.Cmp q12 q53 q34 q8) => have q177 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q171 :);
     have q178 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 0))) q177 2 :); have q181 := (Tropic.Lin.plus _ _ _ _ _ q178 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 9))) q180 :);
     (Tropic.Lin.finish q12 q41 true q34 true (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.spot_intro q12 q41 32 q34 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6))
     (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1)))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 0))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 9))))) (Tropic.Lin.plus _ _ _ _ _ q176 _ q181) 0
     (@Tropic.checked q12 q41 _ 55 rfl rfl) q184 :) :); have q187 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 32 q34 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Classical.byContradiction q186)
     (Tropic.Step.cmp_link _ _ _ _ q170 q125) (Tropic.Mag.twoMark q12 q63) :); have q188 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 32 q34 55 rfl rfl) q170 q125
     (Tropic.Mag.twoMark q12 q63) :); have q189 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q63 _ q117 _ (@Tropic.Mag.times q12 q41 q63 _ q122 2)) _ (Tropic.Mag.plus _ _ _ _ q187 _ q188) :); have q190 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q12 q41 q63 _ (@Tropic.Mag.plus q12 q41 q63 _ (@Tropic.Mag.times q12 q41 q63 _ (Tropic.Mag.ofUnit _ _ q63 _ q65) 3) _ (Tropic.Mag.ofUnit _ _ q63 _ q62)) _ (@Tropic.Mag.plus q12 q41 q63 _ q93 _
     (Tropic.Mag.times _ _ _ _ q116 2))) _ q189 :); have q191 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ q54 q114 q58 _ q190 (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q191 q138) :) :); have q194 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q41 32 q34 55 rfl rfl) q193 :); have q202 := (fun (q195 : Tropic.Cmp q12 q53 q7 q13) =>
     have q199 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.ofUnit q12 q41 q28 _ (Tropic.Mag.negUnit _ _ _ q115)) _ (@Tropic.Mag.strong q12 q41 q28 q27 q26 _
     (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ q54 q114 q58)) _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.weak q12 q41 q28 q53 q8 _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q16 _
     (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) q52 q121 (@Tropic.Mag.twoMark q12 q28)) _ (@Tropic.Mag.weak q12 q41 q28 q53 q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q13 _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q195 q125
     (@Tropic.Mag.twoMark q12 q28))) :); have q200 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q198 _ q197) _ q199 :); have q201 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _
     (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) (Tropic.Step.cmp_link _ _ _ _ q195 q125) _ q200 (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q201 :) :);
     have q203 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q202 :); have q204 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 32))) q194 (Tropic.Pack.spot
     (Nat.pow 55 12)) q203 :); have q227 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) q52 q121 (Tropic.Mag.twoMark q12 q225) :); have q240 := (fun
     (q235 : Tropic.Cmp q12 q53 q27 q8) => have q237 := (Tropic.Mag.plus _ _ _ _ q236 _ (@Tropic.Mag.plus q12 q41 q27 _ (@Tropic.Mag.weak q12 q41 q27 q53 q27 _ (Tropic.spot_intro q12 q41 19 q27 55 rfl rfl) q8 _
     (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q235 (Tropic.Step.cmp_z _ _ _ _ q134) (@Tropic.Mag.twoMark q12 q27)) _ (@Tropic.Mag.weak q12 q41 q27 q53 q8 _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q16 _
     (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) q52 q121 (@Tropic.Mag.twoMark q12 q27))) :); have q238 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q27 _ (@Tropic.Mag.times q12 q41 q27 _
     (@Tropic.Mag.ofUnit q12 q41 q27 _ q65) 2) _ (@Tropic.Mag.ofUnit q12 q41 q27 _ (Tropic.Mag.negUnit _ _ _ q115))) _ q237 :); have q239 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ q54 q114 q58 _ q238 (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q239 :) :); have q241 := (Tropic.Mag.strong _ _ q225 _ _ _
     (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 19 q27 55 rfl rfl) q240 q121 :); have q242 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q12 q41 q225 q53 q27 _
     (Tropic.spot_intro q12 q41 19 q27 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 24 _ 55 rfl rfl) (Tropic.Step.cost_lb q12 q27) (Tropic.Step.cmp_z _ _ _ _ q134) (Tropic.Mag.twoMark q12 q225)) _ q241 :); have q246 := (fun
     (q205 : Tropic.Cmp q12 q53 q7 q35) => have q215 := (Tropic.Op.maxComp q12 q13 q22 (Tropic.Step.cmp_link _ _ _ _ q205 q125) :); have q216 := (Tropic.Lin.ofGood _ _ _ q35 _ _ _ (Tropic.spot_intro q12 q41 13 q24 55 rfl rfl)
     (Tropic.Step.of_zero _ q24 true q215) :); have q220 := (fun (q218 : Tropic.Good q12 true true q35) => have q219 := (Tropic.Step.sign_zero _ q35 (Tropic.Op.maxX q12 q13 q22) q218 :); (Tropic.Step.cmp_link _ _ _ _ q205 q125 q219 :) :);
     have q222 := (fun (q208 : ¬Tropic.Promo q12 false q35 q13) => have q213 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q208 :); have q214 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 55 12)) q213 2 :); have q217 := (Tropic.Lin.plus _ _ _ _ _ q214 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))) q216 :); (Tropic.Lin.finish q12 q41 true q35 true (Tropic.Pack.spot (Nat.pow 55 33))
     (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 11)) (Tropic.Pack.spot (Nat.pow 55 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 13)) (Tropic.Pack.spot (Nat.pow 55 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14)))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 12)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))))) (Tropic.Lin.plus _ _ _ _ _ q212 _ q217) 0
     (@Tropic.checked q12 q41 _ 55 rfl rfl) q220 :) :); have q223 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q222) :); have q224 := (Tropic.Step.cmp_link _ q53 _ _ q223 (Tropic.Step.cmp_link _ _ _ _ q205 q125) :);
     have q226 := (Tropic.Mag.strong _ _ q225 _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) q224 :); have q228 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q226 _ q227) _ (@Tropic.Mag.plus q12 q41 q225 _ (@Tropic.Mag.weak q12 q41 q225 q53 q35 _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q13 _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q223
     (Tropic.Step.cmp_link _ _ _ _ q205 q125) (Tropic.Mag.twoMark q12 q225)) _ (@Tropic.Mag.weak q12 q41 q225 q53 q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q35 _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q205 q125
     (Tropic.Mag.twoMark q12 q225))) :); have q229 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ q54 q114 q58 _ (Tropic.Mag.plus _ _ _ _ q207 _ q228) (@Tropic.checked q12 q41 _ 55 rfl rfl) :);
     have q243 := (Tropic.Mag.plus _ _ _ _ q242 _ (@Tropic.Mag.plus q12 q41 q225 _ (@Tropic.Mag.weak q12 q41 q225 q53 q35 _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q13 _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q223
     (Tropic.Step.cmp_link _ _ _ _ q205 q125) (Tropic.Mag.twoMark q12 q225)) _ (@Tropic.Mag.weak q12 q41 q225 q53 q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q35 _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q205 q125
     (Tropic.Mag.twoMark q12 q225))) :); have q244 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) q224 _
     (Tropic.Mag.plus _ _ _ _ q234 _ q243) (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q229 q244) :) :); have q247 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q246 :); have q369 := (fun (q248 : Tropic.Cmp q12 q53 q7 q25) => have q249 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) _ _
     (Tropic.spot_intro q12 q41 16 q25 55 rfl rfl) q248 q125 (Tropic.Mag.twoMark q12 q63) :); have q266 := (fun (q259 : Tropic.Promo q12 true q25 q5) => have q260 := (Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.promo_cmp _ _ _ _ q259)
     (Tropic.Step.cmp_link _ _ _ _ q248 q125) :); have q261 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) q94 q260 q92 :);
     have q262 := (Tropic.Mag.plus _ _ _ _ q64 _ (Tropic.Mag.plus _ _ _ _ q93 _ q261) :); have q263 := (Tropic.Mag.plus _ _ _ _ q262 _ (@Tropic.Mag.plus q12 q41 q63 _ (@Tropic.Mag.plus q12 q41 q63 _ q116 _ q122) _
     (@Tropic.Mag.plus q12 q41 q63 _ q249 _ (@Tropic.Mag.weak q12 q41 q63 q53 q25 _ (Tropic.spot_intro q12 q41 16 q25 55 rfl rfl) q5 _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q259)
     (Tropic.Step.cmp_link _ _ _ _ q248 q125) (Tropic.Mag.twoMark q12 q63)))) :); have q264 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ q54 q114 q58 _ q263 (@Tropic.checked q12 q41 _ 55 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q264 q138) :) :); have q267 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q266 :); have q272 := (fun (q268 : Tropic.Cmp q12 q53 q25 q16) =>
     have q269 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q63 _ (@Tropic.Mag.plus q12 q41 q63 _ (@Tropic.Mag.times q12 q41 q63 _ (Tropic.Mag.ofUnit _ _ q63 _ q65) 3) _ (Tropic.Mag.ofUnit _ _ q63 _ q62)) _
     (@Tropic.Mag.plus q12 q41 q63 _ q93 _ (Tropic.Mag.times _ _ _ _ q116 2))) _ (@Tropic.Mag.plus q12 q41 q63 _ (@Tropic.Mag.plus q12 q41 q63 _ q117 _ q122) _ (@Tropic.Mag.plus q12 q41 q63 _ q249 _ (@Tropic.Mag.weak q12 q41 q63 q53 q25 _
     (Tropic.spot_intro q12 q41 16 q25 55 rfl rfl) q16 _ (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) q268 (Tropic.Step.cmp_link _ _ _ _ q248 q125) (Tropic.Mag.twoMark q12 q63)))) :); have q270 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ q54 q114 q58 _ q269 (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q270 q138) :) :); have q273 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) q272 :); have q276 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) q273 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))) q275 :);
     have q277 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34))) q267 _ q276 :); have q299 := (fun (q279 : Tropic.Cmp q12 q53 q25 q35) => have q283 := (Tropic.Step.cmp_link _ _ _ _ q279
     (Tropic.Step.cmp_link _ _ _ _ q248 q125) :); have q284 := (Tropic.Step.of_zero _ q24 true (Tropic.Op.maxComp q12 q13 q22 q283) :); have q285 := (Tropic.Lin.ofGood _ _ _ q35 _ _ _ (Tropic.spot_intro q12 q41 13 q24 55 rfl rfl) q284 :);
     have q290 := (fun (q287 : Tropic.Good q12 true true q35) => have q288 := (Tropic.Step.sign_zero _ q35 (Tropic.Op.maxX q12 q13 q22) q287 :); (Tropic.Step.cmp_link _ _ _ _ q279 (Tropic.Step.cmp_link _ _ _ _ q248 q125) q288 :) :);
     have q292 := (fun (q280 : ¬Tropic.Promo q12 false q35 q13) => have q281 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q280 :); have q282 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 55 12)) q281 2 :); have q286 := (Tropic.Lin.plus _ _ _ _ _ q282 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))) q285 :); (Tropic.Lin.finish q12 q41 true q35 true (Tropic.Pack.spot (Nat.pow 55 33))
     (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 11)) (Tropic.Pack.spot (Nat.pow 55 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 13)) (Tropic.Pack.spot (Nat.pow 55 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14)))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 12)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))))) (Tropic.Lin.plus _ _ _ _ _ q212 _ q286) 0
     (@Tropic.checked q12 q41 _ 55 rfl rfl) q290 :) :); have q293 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q292) :); have q294 := (Tropic.Mag.weak _ _ _ q53 _ _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) _ _
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q293 q283 (Tropic.Mag.twoMark q12 q28) :); have q295 := (Tropic.Mag.plus _ _ _ _ q294 _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.weak q12 q41 q28 q53 q25 _
     (Tropic.spot_intro q12 q41 16 q25 55 rfl rfl) q35 _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q279 (Tropic.Step.cmp_link _ _ _ _ q248 q125) (Tropic.Mag.twoMark q12 q28)) _ (@Tropic.Mag.weak q12 q41 q28 q53 q7 _
     (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q25 _ (Tropic.spot_intro q12 q41 16 q25 55 rfl rfl) q248 q125 (Tropic.Mag.twoMark q12 q28))) :); have q296 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _
     (@Tropic.Mag.strong q12 q41 q28 q27 q26 _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ q54 q114 q58) _ (@Tropic.Mag.weak q12 q41 q28 q53 q8 _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q16 _
     (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) q52 q121 (@Tropic.Mag.twoMark q12 q28))) _ q295 :); have q297 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.plus q12 q41 q28 _ q198 _
     (@Tropic.Mag.ofUnit q12 q41 q28 _ q62)) _ (@Tropic.Mag.plus q12 q41 q28 _ q196 _ (@Tropic.Mag.ofUnit q12 q41 q28 _ (Tropic.Mag.negUnit _ _ _ q115)))) _ q296 :); have q298 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) (Tropic.Step.cmp_link _ q53 _ _ q293 q283) _ q297 (@Tropic.checked q12 q41 _ 55 rfl rfl) :);
     (Tropic.Mag.finish _ _ q298 :) :); have q300 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q299 :); have q331 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) _ _
     (Tropic.spot_intro q12 q41 16 q25 55 rfl rfl) q248 q125 (Tropic.Mag.twoMark q12 q28) :); have q346 := (fun (q301 : Tropic.Cmp q12 q53 q25 q36) => have q309 := (Tropic.Step.cmp_link _ _ _ _ q301
     (Tropic.Step.cmp_link _ _ _ _ q248 q125) :); have q316 := (fun (q308 : Tropic.Promo q12 false q36 q5) => have q310 := (Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.promo_cmp _ _ _ _ q308) q309 :);
     have q311 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) q94 q310 q92 :); have q312 := (Tropic.Mag.plus _ _ _ _ q64 _
     (Tropic.Mag.plus _ _ _ _ q93 _ q311) :); have q313 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q63 _ q116 _ q122) _ (@Tropic.Mag.plus q12 q41 q63 _ q249 _ (@Tropic.Mag.plus q12 q41 q63 _
     (@Tropic.Mag.weak q12 q41 q63 q53 q36 _ (Tropic.spot_intro q12 q41 35 q36 55 rfl rfl) q5 _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q308) q309 (Tropic.Mag.twoMark q12 q63)) _
     (@Tropic.Mag.weak q12 q41 q63 q53 q25 _ (Tropic.spot_intro q12 q41 16 q25 55 rfl rfl) q36 _ (Tropic.spot_intro q12 q41 35 q36 55 rfl rfl) q301 (Tropic.Step.cmp_link _ _ _ _ q248 q125) (Tropic.Mag.twoMark q12 q63)))) :);
     have q314 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ q54 q114 q58 _ (Tropic.Mag.plus _ _ _ _ q312 _ q313) (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q314 q138) :) :); have q317 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q316 :); have q318 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 34)) q317 2 :);
     have q321 := (Tropic.Step.of_zero _ q37 true (@Tropic.Op.maxComp q12 q2 _ q309) :); have q322 := (Tropic.Lin.ofGood _ _ _ q36 _ _ _ (Tropic.spot_intro q12 q41 39 q37 55 rfl rfl) q321 :); have q328 := (fun
     (q325 : Tropic.Good q12 true true q36) => have q326 := (Tropic.Step.sign_zero _ q36 (@Tropic.Op.maxX q12 q2 _) q325 :); (Tropic.Step.cmp_link _ _ _ _ q301 (Tropic.Step.cmp_link _ _ _ _ q248 q125) q326 :) :); have q330 := (fun
     (q302 : Tropic.Good q12 false false q13) => have q319 := (Tropic.Lin.ofGood _ _ _ q36 _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) (Tropic.Step.of_zero q12 q13 true q302) :); have q320 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12))) q319 2 :); have q323 := (Tropic.Lin.plus _ _ _ _ _ q320 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 39))) q322 :); have q324 := (Tropic.Lin.plus _ _ _ _ _ q307 _
     (Tropic.Lin.plus _ _ _ _ _ q318 _ q323) :); (Tropic.Lin.finish q12 q41 true q36 true (Tropic.Pack.spot (Nat.pow 55 35)) (Tropic.spot_intro q12 q41 35 q36 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 12)) (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34)))) 2) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 37)) (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 35)) (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 38))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 39)) (Tropic.Pack.spot (Nat.pow 55 37)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 38)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 34)) 2) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 39)))))) q324 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q328 :) :); have q338 := (fun (q332 : ¬Tropic.Promo q12 true q36 q13) =>
     have q333 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q332 :); have q334 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12))) q333 2 :);
     have q335 := (Tropic.Lin.plus _ _ _ _ _ q334 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 39))) q322 :); have q336 := (Tropic.Lin.plus _ _ _ _ _ q307 _ (Tropic.Lin.plus _ _ _ _ _ q318 _ q335) :);
     (Tropic.Lin.finish q12 q41 true q36 true (Tropic.Pack.spot (Nat.pow 55 35)) (Tropic.spot_intro q12 q41 35 q36 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 12)) (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 37))
     (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 35)) (Tropic.Pack.spot (Nat.pow 55 36)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 38))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 39)) (Tropic.Pack.spot (Nat.pow 55 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 38))))))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 34)) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12))) 2)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 39)))))) q336 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q328 :) :); have q339 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q338) :);
     have q340 := (Tropic.Mag.weak _ _ _ q53 _ _ (Tropic.spot_intro q12 q41 35 q36 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q339 q309 (Tropic.Mag.twoMark q12 q28) :); have q341 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 16 q25 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 35 q36 55 rfl rfl) q301 (Tropic.Step.cmp_link _ _ _ _ q248 q125) (Tropic.Mag.twoMark q12 q28) :); have q342 := (Tropic.Mag.plus _ _ _ _ q331 _
     (Tropic.Mag.plus _ _ _ _ q340 _ q341) :); have q343 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.strong q12 q41 q28 q27 q26 _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ q54 q114 q58) _
     (@Tropic.Mag.weak q12 q41 q28 q53 q8 _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q16 _ (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) q52 q121 (Tropic.Mag.twoMark q12 q28))) _ q342 :); have q344 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.plus q12 q41 q28 _ q198 _ (@Tropic.Mag.ofUnit q12 q41 q28 _ q62)) _ (@Tropic.Mag.plus q12 q41 q28 _ q196 _ (@Tropic.Mag.ofUnit q12 q41 q28 _ (Tropic.Mag.negUnit _ _ _ q115)))) _ q343 :);
     have q345 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) q330 _ q344 (@Tropic.checked q12 q41 _ 55 rfl rfl) :);
     (Tropic.Mag.finish _ _ q345 :) :); have q347 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 35 q36 55 rfl rfl) q346 :); have q348 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 33))) q300 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 35))) q347 :); have q349 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 32)) q278 _ q348 :); have q360 := (fun (q358 : Tropic.Good q12 true false q25) =>
     have q359 := (Tropic.Step.sign_zero _ _ q358 (@Iff.mp _ _ (@Tropic.Op.leSub q12 q20 _) (@Normal.htail_lip q5 a q2 q3)) :); (Tropic.Step.cmp_link _ _ _ _ q248 q125 q359 :) :); have q362 := (fun (q250 : ¬Tropic.Cmp q12 q53 q25 q27) =>
     have q352 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 19 q27 55 rfl rfl) q250 :); have q355 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 19))) q352 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 43))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q353 q354) :); have q356 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 42))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q350 q351) _ q355 :);
     have q357 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q258 _ q277) _ (Tropic.Lin.plus _ _ _ _ _ q349 _ q356) :); (Tropic.Lin.finish q12 q41 true q25 false (Tropic.Pack.spot (Nat.pow 55 16))
     (Tropic.spot_intro q12 q41 16 q25 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3))
     (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 12)) (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.spot
     (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot (Nat.pow 55 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 35)) (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 38)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 38)) (Tropic.Pack.spot (Nat.pow 55 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 41)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 42))
     (Tropic.Pack.spot (Nat.pow 55 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 43)) (Tropic.Pack.spot (Nat.pow 55 19))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 40)))))))) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 35))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 42))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 43))))))) q357 0
     (@Tropic.checked q12 q41 _ 55 rfl rfl) q360 :) :); have q363 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 16 q25 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 19 q27 55 rfl rfl) (Classical.byContradiction q362)
     (Tropic.Step.cmp_link _ _ _ _ q248 q125) (Tropic.Mag.twoMark q12 q63) :); have q364 := (Tropic.Mag.plus _ _ _ _ q122 _ (Tropic.Mag.plus _ _ _ _ q249 _ q363) :); have q365 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q132 _ q135) _ q364 :); have q366 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q63 _ (@Tropic.Mag.plus q12 q41 q63 _ (@Tropic.Mag.times q12 q41 q63 _ (Tropic.Mag.ofUnit _ _ q63 _ q65) 2) _
     (Tropic.Mag.ofUnit _ _ q63 _ q62)) _ (@Tropic.Mag.plus q12 q41 q63 _ q93 _ q116)) _ q365 :); have q367 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ q54 q114 q58 _ q366
     (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q367 q138) :) :); have q370 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q41 16 q25 55 rfl rfl) q369 :);
     have q371 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 33)) q247 (Tropic.Pack.spot (Nat.pow 55 16)) q370 :); have q374 := (fun (q102 : ¬Tropic.Cmp q12 q53 q7 q4) => have q109 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q102 :); have q110 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 2)) q109 2 :); have q111 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q108) _ q110 :);
     have q372 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q111 _ q169) _ (Tropic.Lin.plus _ _ _ _ _ q204 _ q371) :); (Tropic.Lin.finish q12 q41 false q7 false (Tropic.Pack.spot (Nat.pow 55 22))
     (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 2))
     (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 22))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1)))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 14)) (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot (Nat.pow 55 15)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10)))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 2)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 4)) (Tropic.Pack.spot (Nat.pow 55 3)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 32))) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 16))))) q372 0
     (@Tropic.checked q12 q41 _ 55 rfl rfl) q125 :) :); have q375 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q374) q125 :); have q379 := (fun (q101 : Tropic.Promo q12 false q4 q13) =>
     have q376 := (Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.promo_cmp _ _ _ _ q101) q375 :); have q377 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.plus q12 q41 q28 _ q198 _
     (@Tropic.Mag.ofUnit q12 q41 q28 _ q62)) _ (@Tropic.Mag.plus q12 q41 q28 _ q196 _ (@Tropic.Mag.ofUnit q12 q41 q28 _ (Tropic.Mag.negUnit _ _ _ q115)))) _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.plus q12 q41 q28 _
     (@Tropic.Mag.strong q12 q41 q28 q27 q26 _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ q54 q114 q58) _ (@Tropic.Mag.weak q12 q41 q28 q53 q8 _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q16 _
     (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) q52 q121 (Tropic.Mag.twoMark q12 q28))) _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.weak q12 q41 q28 q53 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q13 _
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q101) q375 (Tropic.Mag.twoMark q12 q28)) _ (@Tropic.Mag.weak q12 q41 q28 q53 q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q4 _
     (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) (Classical.byContradiction q374) q125 (Tropic.Mag.twoMark q12 q28)))) :); have q378 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _
     (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) q376 _ q377 (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q378 :) :); have q380 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q379 :); have q396 := (fun (q392 : Tropic.Promo q12 true q4 q13) => have q393 := (Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.promo_cmp _ _ _ _ q392) q375 :);
     have q394 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.plus q12 q41 q28 _ q198 _ (@Tropic.Mag.ofUnit q12 q41 q28 _ q62)) _ (@Tropic.Mag.plus q12 q41 q28 _ q196 _ (@Tropic.Mag.ofUnit q12 q41 q28 _
     (Tropic.Mag.negUnit _ _ _ q115)))) _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.strong q12 q41 q28 q27 q26 _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ q54 q114 q58) _
     (@Tropic.Mag.weak q12 q41 q28 q53 q8 _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q16 _ (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) q52 q121 (Tropic.Mag.twoMark q12 q28))) _ (@Tropic.Mag.plus q12 q41 q28 _
     (@Tropic.Mag.weak q12 q41 q28 q53 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q13 _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q392) q375 (Tropic.Mag.twoMark q12 q28)) _
     (@Tropic.Mag.weak q12 q41 q28 q53 q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) (Classical.byContradiction q374) q125 (Tropic.Mag.twoMark q12 q28)))) :);
     have q395 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) q393 _ q394 (@Tropic.checked q12 q41 _ 55 rfl rfl) :);
     (Tropic.Mag.finish _ _ q395 :) :); have q397 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q396 :); have q407 := (fun (q402 : Tropic.Cmp q12 q53 q4 q27) => have q403 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q132 _ q135) _ (@Tropic.Mag.plus q12 q41 q63 _ q122 _ (@Tropic.Mag.plus q12 q41 q63 _ (@Tropic.Mag.weak q12 q41 q63 q53 q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q4 _
     (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) (Classical.byContradiction q374) q125 (Tropic.Mag.twoMark q12 q63)) _ (@Tropic.Mag.weak q12 q41 q63 q53 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q27 _
     (Tropic.spot_intro q12 q41 19 q27 55 rfl rfl) q402 q375 (Tropic.Mag.twoMark q12 q63)))) :); have q404 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q63 _ (@Tropic.Mag.plus q12 q41 q63 _ (@Tropic.Mag.times q12 q41 q63 _
     (Tropic.Mag.ofUnit _ _ q63 _ q65) 2) _ (Tropic.Mag.ofUnit _ _ q63 _ q62)) _ (@Tropic.Mag.plus q12 q41 q63 _ q93 _ q116)) _ q403 :); have q405 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ q54 q114 q58 _ q404 (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q405 q138) :) :); have q408 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q12 q41 19 q27 55 rfl rfl) q407 :); have q409 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 19))) q408 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 43)))
     (@Tropic.Lin.ofGood q12 q41 _ q4 _ _ _ q353 q354) :); have q414 := (fun (q411 : Tropic.Good q12 true true q4) => have q412 := (Tropic.Step.sign_zero q12 q4 (@And.left _ _ (@Normal.htail_bounds q2 q3)) q411 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q374) q125 q412 :) :); have q425 := (fun (q95 : ¬Tropic.Cmp q12 q53 q4 q5) => have q390 := (fun (q389 : Tropic.Promo q12 false q4 q5) => q95
     (Tropic.Step.promo_cmp _ _ _ _ q389) :); have q391 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q390 :); have q398 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 34)) q391
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12))) q397 :); have q416 := (fun (q383 : ¬Tropic.Good q12 false false q36) => have q399 := (Tropic.Step.of_zero _ q37 true (@Tropic.Op.maxComp q12 q2 _ q383) :);
     have q400 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q12 q41 39 q37 55 rfl rfl) q399 :); have q401 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 39))) q400 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 42))) (@Tropic.Lin.ofGood q12 q41 _ q4 _ _ _ q350 q351) :); have q410 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q388 _ q398) _ (Tropic.Lin.plus _ _ _ _ _ q401 _ q409) :);
     (Tropic.Lin.finish q12 q41 true q4 true (Tropic.Pack.spot (Nat.pow 55 2)) (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 12)) (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 37)) (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 39)) (Tropic.Pack.spot (Nat.pow 55 37))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 38)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 38)) (Tropic.Pack.spot (Nat.pow 55 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 41))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 42)) (Tropic.Pack.spot (Nat.pow 55 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 43)) (Tropic.Pack.spot (Nat.pow 55 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 40))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 34)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 42)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 43)))))) q410 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q414 :) :); have q418 := (fun (q382 : Tropic.Cmp q12 q53 q4 q36) =>
     Tropic.Step.cmp_link _ _ _ _ q382 q375 (Classical.byContradiction q416) :); have q419 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 35 q36 55 rfl rfl) q418 :); have q420 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 35))) q419 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 42))) (@Tropic.Lin.ofGood q12 q41 _ q4 _ _ _ q350 q351) :); have q423 := (fun (q96 : ¬Tropic.Promo q12 true q4 q5) =>
     have q100 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q96 :); have q381 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34))) q100 (Tropic.Pack.spot
     (Nat.pow 55 12)) q380 :); have q421 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q99 _ q381) _ (Tropic.Lin.plus _ _ _ _ _ q420 _ q409) :); (Tropic.Lin.finish q12 q41 true q4 true (Tropic.Pack.spot (Nat.pow 55 2))
     (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 12)) (Tropic.Pack.spot
     (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 35)) (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 38))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 38)) (Tropic.Pack.spot (Nat.pow 55 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 41)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 42)) (Tropic.Pack.spot (Nat.pow 55 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 43)) (Tropic.Pack.spot
     (Nat.pow 55 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 40))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34))) (Tropic.Pack.spot (Nat.pow 55 12)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 42)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 19))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 43)))))) q421 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q414 :) :); have q424 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q423) :); (q95 q424 :) :); have q426 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q425) q375 :); have q427 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) q94 q426 q92 :);
     have q428 := (Tropic.Mag.plus _ _ _ _ q64 _ (Tropic.Mag.plus _ _ _ _ q93 _ q427) :); have q429 := (Tropic.Mag.plus _ _ _ _ q428 _ (@Tropic.Mag.plus q12 q41 q63 _ (@Tropic.Mag.plus q12 q41 q63 _ q116 _ q122) _
     (@Tropic.Mag.plus q12 q41 q63 _ (@Tropic.Mag.weak q12 q41 q63 q53 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q5 _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) (Classical.byContradiction q425) q375 (Tropic.Mag.twoMark q12 q63)) _
     (@Tropic.Mag.weak q12 q41 q63 q53 q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) (Classical.byContradiction q374) q125 (Tropic.Mag.twoMark q12 q63)))) :);
     have q431 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ q54 q114 q58 _ q429 q430 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q431 q138) :) :);
     have q434 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) q433 :); have q436 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) q434 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 3))) q435 :); have q437 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q51) _ q436 :); have q1041 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q225 _
     (@Tropic.Mag.ofUnit q12 q41 q225 _ q62) _ q231) _ (@Tropic.Mag.plus q12 q41 q225 _ q233 _ (@Tropic.Mag.weak q12 q41 q225 q53 q27 _ (Tropic.spot_intro q12 q41 19 q27 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 24 _ 55 rfl rfl)
     (Tropic.Step.cost_lb q12 q27) (Tropic.Step.cmp_z _ _ _ _ q134) (Tropic.Mag.twoMark q12 q225))) :); have q1183 := (fun (q1090 : Tropic.Cmp q12 q53 q7 q5) => have q1101 := (fun (q1096 : Tropic.Cmp q12 q53 q8 q16) =>
     have q1097 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q63 _ (@Tropic.Mag.weak q12 q41 q63 q28 q5 _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q26 _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) q94
     (@Tropic.Step.cmp_link q12 q53 q7 q5 q1090 q125) q92) _ q116) _ (@Tropic.Mag.plus q12 q41 q63 _ (@Tropic.Mag.weak q12 q41 q63 q53 q8 _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q16 _
     (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) q1096 q121 (Tropic.Mag.twoMark q12 q63)) _ (@Tropic.Mag.weak q12 q41 q63 q53 q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q5 _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q1090 q125
     (Tropic.Mag.twoMark q12 q63))) :); have q1098 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q63 _ (Tropic.Mag.ofUnit _ _ q63 _ q65) _ (@Tropic.Mag.plus q12 q41 q63 _ (Tropic.Mag.ofUnit _ _ q63 _ q62) _ q93)) _ q1097 :);
     have q1099 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ q54 q114 q58 _ q1098 (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q1099 q138) :) :);
     have q1102 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) q1101 :); have q1103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) q1102 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 3))) q435 :); have q1108 := (fun (q1104 : Tropic.Promo q12 true q8 q13) => have q1105 := (Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.promo_cmp _ _ _ _ q1104) q121 :);
     have q1106 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.ofUnit q12 q41 q28 _ (Tropic.Mag.negUnit _ _ _ q65)) _ q197) _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.weak q12 q41 q28 q28 q5 _
     (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q26 _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) q94 (@Tropic.Step.cmp_link q12 q53 q7 q5 q1090 q125) (Tropic.Mag.rootMark q12 q28)) _ (@Tropic.Mag.plus q12 q41 q28 _
     (@Tropic.Mag.weak q12 q41 q28 q53 q8 _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q13 _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1104) q121 (Tropic.Mag.twoMark q12 q28)) _
     (@Tropic.Mag.weak q12 q41 q28 q53 q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q5 _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q1090 q125 (Tropic.Mag.twoMark q12 q28)))) :); have q1107 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) q1105 _ q1106 (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q1107 :) :);
     have q1109 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q1108 :); have q1110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 9)) q438 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 12))) q1109 :); have q1119 := (fun (q1116 : Tropic.Cmp q12 q53 q8 q13) => have q1117 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.ofUnit q12 q41 q28 _ (Tropic.Mag.negUnit _ _ _ q65)) _ q197) _
     (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.weak q12 q41 q28 q28 q5 _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q26 _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) q94 (@Tropic.Step.cmp_link q12 q53 q7 q5 q1090 q125)
     (Tropic.Mag.rootMark q12 q28)) _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.weak q12 q41 q28 q53 q8 _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q13 _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q1116 q121
     (Tropic.Mag.twoMark q12 q28)) _ (@Tropic.Mag.weak q12 q41 q28 q53 q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q5 _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q1090 q125 (Tropic.Mag.twoMark q12 q28)))) :);
     have q1118 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) (Tropic.Step.cmp_link _ _ _ _ q1116 q121) _ q1117
     (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q1118 :) :); have q1120 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q1119 :); have q1121 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 55 32)) q460 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12))) q1120 :); have q1133 := (fun (q1094 : Tropic.Good q12 false false q35) => have q1122 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _
     (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) (Tropic.Step.of_zero _ _ true q1094) :); have q1123 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) q1122 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 16))) q483 :); have q1124 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.plus q12 q41 _ q8 _ q459 _ q1103) _ (Tropic.Lin.plus _ _ _ _ _ q1121 _ q1123) :); have q1126 := (fun (q1115 : ¬Tropic.Good q12 true false q8) =>
     Tropic.Lin.finish q12 q41 true q8 false (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot
     (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14))
     (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot (Nat.pow 55 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16)))))) q1124 0
     (@Tropic.checked q12 q41 _ 55 rfl rfl) q1115 :); have q1129 := (fun (q1114 : Tropic.Good q12 true true q8) => have q1127 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q1126) q1114 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q60) q58 (Tropic.Step.prod_right q12 q7 q8 q9 rfl q1127) :) :); have q1131 := (fun (q1095 : ¬Tropic.Cmp q12 q53 q8 q35) => have q1111 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q1095 :); have q1112 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) q1111 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16))) q483 :);
     have q1113 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q447 _ q1103) _ (Tropic.Lin.plus _ _ _ _ _ q1110 _ q1112) :); (Tropic.Lin.finish q12 q41 true q8 true (Tropic.Pack.spot (Nat.pow 55 0))
     (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot
     (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot (Nat.pow 55 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))))) (Tropic.Pack.spot (Nat.pow 55 8)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16)))))) q1113 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q1129 :) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1131) q121 q1094 :) :); have q1134 := (Tropic.Step.of_zero _ q24 true (Tropic.Op.maxComp q12 q13 q22 q1133) :); have q1135 := (Tropic.Lin.ofGood _ _ _ q35 _ _ _
     (Tropic.spot_intro q12 q41 13 q24 55 rfl rfl) q1134 :); have q1156 := (fun (q1137 : Tropic.Good q12 true true q35) => have q1144 := (Tropic.Step.sign_zero _ q35 (Tropic.Op.maxX q12 q13 q22) q1137 :);
     have q1145 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) (Tropic.Step.of_zero _ _ true q1144) :); have q1146 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) q1145
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16))) q483 :); have q1147 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.plus q12 q41 _ q8 _ q459 _ q1103) _ (Tropic.Lin.plus _ _ _ _ _ q1121 _ q1146) :); have q1149 := (fun
     (q1143 : ¬Tropic.Good q12 true false q8) => Tropic.Lin.finish q12 q41 true q8 false (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot
     (Nat.pow 55 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 16)))))) q1147 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q1143 :); have q1152 := (fun (q1142 : Tropic.Good q12 true true q8) => have q1150 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q1149) q1142 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q60) q58 (Tropic.Step.prod_right q12 q7 q8 q9 rfl q1150) :) :); have q1154 := (fun (q1138 : ¬Tropic.Cmp q12 q53 q8 q35) => have q1139 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q1138 :); have q1140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) q1139 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16))) q483 :);
     have q1141 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q447 _ q1103) _ (Tropic.Lin.plus _ _ _ _ _ q1110 _ q1140) :); (Tropic.Lin.finish q12 q41 true q8 true (Tropic.Pack.spot (Nat.pow 55 0))
     (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot
     (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot (Nat.pow 55 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))))) (Tropic.Pack.spot (Nat.pow 55 8)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16)))))) q1141 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q1152 :) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1154) q121 q1144 :) :); have q1158 := (fun (q1091 : ¬Tropic.Promo q12 false q35 q13) => have q1092 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q1091 :); have q1093 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 12)) q1092 2 :); have q1136 := (Tropic.Lin.plus _ _ _ _ _ q1093 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 13))) q1135 :); (Tropic.Lin.finish q12 q41 true q35 true (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 11)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 13)) (Tropic.Pack.spot (Nat.pow 55 11)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 12)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 13))))) (Tropic.Lin.plus _ _ _ _ _ q212 _ q1136) 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q1156 :) :); have q1159 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1158) :);
     have q1160 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) q94 (Tropic.Step.cmp_link _ _ _ _ q1090 q125) (Tropic.Mag.rootMark q12 q28) :);
     have q1167 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q1119 :); have q1168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 32)) q460 (Tropic.Pack.spot (Nat.pow 55 12)) q1167 :);
     have q1169 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q12 q41 13 q24 55 rfl rfl) q1134 :); have q1170 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))) q1169 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 16))) q483 :); have q1171 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q470 _ q1103) _ (Tropic.Lin.plus _ _ _ _ _ q1168 _ q1170) :); have q1173 := (fun
     (q1166 : ¬Tropic.Good q12 true false q8) => Tropic.Lin.finish q12 q41 true q8 false (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot
     (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 11)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 13)) (Tropic.Pack.spot (Nat.pow 55 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot (Nat.pow 55 15)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 16)))))) q1171 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q1166 :); have q1176 := (fun (q1165 : Tropic.Good q12 true true q8) => have q1174 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q1173) q1165 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q60) q58 (Tropic.Step.prod_right q12 q7 q8 q9 rfl q1174) :) :); have q1178 := (fun (q1161 : ¬Tropic.Cmp q12 q53 q8 q35) => have q1162 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q1161 :); have q1163 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) q1162 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16))) q483 :);
     have q1164 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q447 _ q1103) _ (Tropic.Lin.plus _ _ _ _ _ q1110 _ q1163) :); (Tropic.Lin.finish q12 q41 true q8 true (Tropic.Pack.spot (Nat.pow 55 0))
     (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot
     (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot (Nat.pow 55 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))))) (Tropic.Pack.spot (Nat.pow 55 8)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16)))))) q1164 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q1176 :) :);
     have q1179 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) (Classical.byContradiction q1178) q121 (Tropic.Mag.twoMark q12 q28) :);
     have q1180 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1160 _ q1179) _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.weak q12 q41 q28 q53 q35 _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q13 _
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q1159 q1133 (Tropic.Mag.twoMark q12 q28)) _ (@Tropic.Mag.weak q12 q41 q28 q53 q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q5 _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q1090 q125
     (Tropic.Mag.twoMark q12 q28))) :); have q1181 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.ofUnit q12 q41 q28 _ (Tropic.Mag.negUnit _ _ _ q65)) _ q197) _ q1180 :);
     have q1182 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) (Tropic.Step.cmp_link _ q53 _ _ q1159 q1133) _ q1181
     (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q1182 :) :); have q1312 := (fun (q495 : Tropic.Cmp q12 q53 q7 q4) => have q707 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) _ _
     (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q495 q125 (Tropic.Mag.rootMark q12 q53) :); have q759 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q495 q125
     (Tropic.Mag.twoMark q12 q225) :); have q911 := (fun (q909 : Tropic.Good q12 true true q4) => have q910 := (Tropic.Step.sign_zero q12 q4 (@And.left _ _ (@Normal.htail_bounds q2 q3)) q909 :);
     (Tropic.Step.cmp_link _ _ _ _ q495 q125 q910 :) :); have q1081 := (fun (q507 : Tropic.Cmp q12 q53 q4 q6) => have q521 := (Tropic.Step.cmp_link _ _ _ _ q507 (Tropic.Step.cmp_link _ _ _ _ q495 q125) :); have q704 := (fun
     (q517 : Tropic.Cmp q12 q53 q6 q5) => have q538 := (fun (q518 : Tropic.Cmp q12 q53 q8 q16) => have q524 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q53 _ (@Tropic.Mag.ofUnit q12 q41 q53 _ (Tropic.Mag.negUnit _ _ _ q115)) _
     (@Tropic.Mag.weak q12 q41 q53 q53 q8 _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q16 _ (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) q518 q121 (Tropic.Mag.rootMark q12 q53))) _ (@Tropic.Mag.plus q12 q41 q53 _
     (@Tropic.Mag.weak q12 q41 q53 q53 q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q495 q125 (Tropic.Mag.rootMark q12 q53)) _ (@Tropic.Mag.plus q12 q41 q53 _
     (@Tropic.Mag.weak q12 q41 q53 q53 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q6 _ (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) q507 (Tropic.Step.cmp_link _ _ _ _ q495 q125) (Tropic.Mag.rootMark q12 q53)) _
     (@Tropic.Mag.weak q12 q41 q53 q53 q6 _ (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) q5 _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q517 q521 (Tropic.Mag.rootMark q12 q53)))) :); have q528 := (fun
     (q519 : Tropic.Cmp q12 q53 q29 q26) => have q520 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 23 q9 55 rfl rfl) (Classical.byContradiction q60) q58
     (@Tropic.Mag.forceMark q12 q41 q53 q28 _ (Tropic.spot_intro q12 q41 20 q29 55 rfl rfl) _ (@Tropic.Mag.plus q12 q41 q53 _ q68 _ (@Tropic.Mag.weak q12 q41 q53 q53 q29 _ (Tropic.spot_intro q12 q41 20 q29 55 rfl rfl) q26 _
     (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) q519 q71 (Tropic.Mag.rootMark q12 q53))) (@Tropic.checked q12 q41 _ 55 rfl rfl)) :); have q522 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) _ _
     (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) q94 (Tropic.Step.cmp_link _ _ _ _ q517 q521) (@Tropic.Mag.forceMark q12 q41 q53 q28 _ (Tropic.spot_intro q12 q41 20 q29 55 rfl rfl) _ (@Tropic.Mag.plus q12 q41 q53 _ q68 _
     (@Tropic.Mag.weak q12 q41 q53 q53 q29 _ (Tropic.spot_intro q12 q41 20 q29 55 rfl rfl) q26 _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) q519 q71 (Tropic.Mag.rootMark q12 q53))) (@Tropic.checked q12 q41 _ 55 rfl rfl)) :);
     have q523 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q53 _ (@Tropic.Mag.ofUnit q12 q41 q53 _ q65) _ (@Tropic.Mag.ofUnit q12 q41 q53 _ q62)) _ (Tropic.Mag.plus _ _ _ _ q520 _ q522) :);
     have q527 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ q54 q525 q58 _ (Tropic.Mag.plus _ _ _ _ q523 _ q524) q526 :); (Tropic.Mag.finish _ _ q527 :) :);
     have q529 := (Tropic.Mag.weak _ _ _ q53 _ _ (Tropic.spot_intro q12 q41 20 q29 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 21 q28 55 rfl rfl) (Tropic.Step.cost_ub _ _ q528) q71 (Tropic.Mag.twoMark q12 q63) :);
     have q530 := (Tropic.Mag.plus _ _ _ _ q66 _ (Tropic.Mag.plus _ _ _ _ q529 _ q90) :); have q531 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q41 20 q29 55 rfl rfl) _ q530 (@Tropic.checked q12 q41 _ 55 rfl rfl) :);
     have q532 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 23 q9 55 rfl rfl) (Classical.byContradiction q60) q58 q531 :); have q533 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) q94 (Tropic.Step.cmp_link _ _ _ _ q517 q521) q531 :); have q534 := (Tropic.Mag.plus _ _ _ _ q64 _ (Tropic.Mag.plus _ _ _ _ q532 _ q533) :);
     have q535 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q63 _ q116 _ (@Tropic.Mag.weak q12 q41 q63 q53 q8 _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q16 _ (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) q518 q121
     (Tropic.Mag.twoMark q12 q63))) _ (@Tropic.Mag.plus q12 q41 q63 _ (@Tropic.Mag.weak q12 q41 q63 q53 q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q495 q125
     (Tropic.Mag.twoMark q12 q63)) _ (@Tropic.Mag.plus q12 q41 q63 _ (@Tropic.Mag.weak q12 q41 q63 q53 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q6 _ (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) q507
     (Tropic.Step.cmp_link _ _ _ _ q495 q125) (Tropic.Mag.twoMark q12 q63)) _ (@Tropic.Mag.weak q12 q41 q63 q53 q6 _ (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) q5 _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q517 q521
     (Tropic.Mag.twoMark q12 q63)))) :); have q536 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ q54 q114 q58 _ (Tropic.Mag.plus _ _ _ _ q534 _ q535) q526 :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q536 q138) :) :); have q539 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) q538 :); have q540 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 4))) q539 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))) q435 :); have q544 := (fun (q541 : Tropic.Cmp q12 q53 q8 q13) => have q542 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _
     (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.ofUnit q12 q41 q28 _ (Tropic.Mag.negUnit _ _ _ q65)) _ (@Tropic.Mag.ofUnit q12 q41 q28 _ q62)) _ (@Tropic.Mag.plus q12 q41 q28 _ q196 _ (@Tropic.Mag.weak q12 q41 q28 q28 q5 _
     (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q26 _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) q94 (Tropic.Step.cmp_link _ _ _ _ q517 q521) (Tropic.Mag.rootMark q12 q28)))) _ (@Tropic.Mag.plus q12 q41 q28 _
     (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.weak q12 q41 q28 q53 q8 _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q13 _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q541 q121 (Tropic.Mag.twoMark q12 q28)) _
     (@Tropic.Mag.weak q12 q41 q28 q53 q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q495 q125 (Tropic.Mag.twoMark q12 q28))) _ (@Tropic.Mag.plus q12 q41 q28 _
     (@Tropic.Mag.weak q12 q41 q28 q53 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q6 _ (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) q507 (Tropic.Step.cmp_link _ _ _ _ q495 q125) (Tropic.Mag.twoMark q12 q28)) _
     (@Tropic.Mag.weak q12 q41 q28 q53 q6 _ (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) q5 _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q517 q521 (Tropic.Mag.twoMark q12 q28)))) :); have q543 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) (Tropic.Step.cmp_link _ _ _ _ q541 q121) _ q542 (@Tropic.checked q12 q41 _ 55 rfl rfl) :);
     (Tropic.Mag.finish _ _ q543 :) :); have q545 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q544 :); have q546 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 32)) q460
     (Tropic.Pack.spot (Nat.pow 55 12)) q545 :); have q553 := (fun (q549 : Tropic.Promo q12 true q8 q13) => have q550 := (Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.promo_cmp _ _ _ _ q549) q121 :); have q551 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.ofUnit q12 q41 q28 _ (Tropic.Mag.negUnit _ _ _ q65)) _ (@Tropic.Mag.ofUnit q12 q41 q28 _ q62)) _ (@Tropic.Mag.plus q12 q41 q28 _ q196 _
     (@Tropic.Mag.weak q12 q41 q28 q28 q5 _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q26 _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) q94 (Tropic.Step.cmp_link _ _ _ _ q517 q521) (Tropic.Mag.rootMark q12 q28)))) _
     (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.weak q12 q41 q28 q53 q8 _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q13 _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q549) q121 (Tropic.Mag.twoMark q12 q28)) _ (@Tropic.Mag.weak q12 q41 q28 q53 q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q495 q125
     (Tropic.Mag.twoMark q12 q28))) _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.weak q12 q41 q28 q53 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q6 _ (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) q507
     (Tropic.Step.cmp_link _ _ _ _ q495 q125) (Tropic.Mag.twoMark q12 q28)) _ (@Tropic.Mag.weak q12 q41 q28 q53 q6 _ (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) q5 _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q517 q521
     (Tropic.Mag.twoMark q12 q28)))) :); have q552 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) q550 _ q551
     (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q552 :) :); have q554 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q553 :); have q555 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 55 9)) q438 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12))) q554 :); have q561 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q544 :);
     have q562 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 32)) q460 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12))) q561 :); have q574 := (fun (q547 : Tropic.Good q12 false false q35) =>
     have q563 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) (Tropic.Step.of_zero _ _ true q547) :); have q564 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) q563
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16))) q483 :); have q565 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.plus q12 q41 _ q8 _ q459 _ q540) _ (Tropic.Lin.plus _ _ _ _ _ q562 _ q564) :); have q567 := (fun
     (q560 : ¬Tropic.Good q12 true false q8) => Tropic.Lin.finish q12 q41 true q8 false (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot
     (Nat.pow 55 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 16)))))) q565 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q560 :); have q570 := (fun (q559 : Tropic.Good q12 true true q8) => have q568 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q567) q559 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q60) q58 (Tropic.Step.prod_right q12 q7 q8 q9 rfl q568) :) :); have q572 := (fun (q548 : ¬Tropic.Cmp q12 q53 q8 q35) => have q556 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q548 :); have q557 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) q556 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16))) q483 :);
     have q558 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.plus q12 q41 _ q8 _ q447 _ q540) _ (Tropic.Lin.plus _ _ _ _ _ q555 _ q557) :); (Tropic.Lin.finish q12 q41 true q8 true (Tropic.Pack.spot (Nat.pow 55 0))
     (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot
     (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot (Nat.pow 55 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))))) (Tropic.Pack.spot (Nat.pow 55 8)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16)))))) q558 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q570 :) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q572) q121 q547 :) :); have q575 := (Tropic.Step.of_zero _ q24 true (Tropic.Op.maxComp q12 q13 q22 q574) :); have q576 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _
     (Tropic.spot_intro q12 q41 13 q24 55 rfl rfl) q575 :); have q577 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))) q576 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16))) q483 :);
     have q578 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q470 _ q540) _ (Tropic.Lin.plus _ _ _ _ _ q546 _ q577) :); have q642 := (Tropic.Lin.ofGood _ _ _ q35 _ _ _ (Tropic.spot_intro q12 q41 13 q24 55 rfl rfl) q575 :);
     have q663 := (fun (q644 : Tropic.Good q12 true true q35) => have q651 := (Tropic.Step.sign_zero _ q35 (Tropic.Op.maxX q12 q13 q22) q644 :); have q652 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl)
     (Tropic.Step.of_zero _ _ true q651) :); have q653 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) q652 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16))) q483 :);
     have q654 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.plus q12 q41 _ q8 _ q459 _ q540) _ (Tropic.Lin.plus _ _ _ _ _ q562 _ q653) :); have q656 := (fun (q650 : ¬Tropic.Good q12 true false q8) => Tropic.Lin.finish q12 q41 true q8 false
     (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0))
     (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.spot (Nat.pow 55 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot (Nat.pow 55 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10)))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16)))))) q654 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q650 :); have q659 := (fun
     (q649 : Tropic.Good q12 true true q8) => have q657 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q656) q649 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q60) q58
     (Tropic.Step.prod_right q12 q7 q8 q9 rfl q657) :) :); have q661 := (fun (q645 : ¬Tropic.Cmp q12 q53 q8 q35) => have q646 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q645 :);
     have q647 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) q646 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16))) q483 :); have q648 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q447 _ q540) _ (Tropic.Lin.plus _ _ _ _ _ q555 _ q647) :); (Tropic.Lin.finish q12 q41 true q8 true (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7))
     (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot
     (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 16)) (Tropic.Pack.spot (Nat.pow 55 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))))) (Tropic.Pack.spot (Nat.pow 55 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16)))))) q648 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q659 :) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q661) q121 q651 :) :); have q665 := (fun
     (q639 : ¬Tropic.Promo q12 false q35 q13) => have q640 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q639 :); have q641 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 12)) q640 2 :);
     have q643 := (Tropic.Lin.plus _ _ _ _ _ q641 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))) q642 :); (Tropic.Lin.finish q12 q41 true q35 true (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 11)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 13)) (Tropic.Pack.spot (Nat.pow 55 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 55 12)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))))) (Tropic.Lin.plus _ _ _ _ _ q212 _ q643) 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q663 :) :); have q666 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q665) :); have q674 := (Tropic.Lin.ofGood _ _ _ q34 _ _ _ (Tropic.spot_intro q12 q41 13 q24 55 rfl rfl) q575 :); have q675 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 13))) q674 2 :); have q695 := (fun (q586 : Tropic.Cmp q12 q53 q8 q34) => have q590 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 32 q34 55 rfl rfl) q586 q121
     (Tropic.Mag.rootMark q12 q53) :); have q633 := (fun (q612 : Tropic.Cmp q12 q53 q34 q32) => have q625 := (fun (q622 : Tropic.Good q12 true true q32) => have q623 := (Tropic.Step.sign_zero _ q32 (@Tropic.Op.maxX q12 q14 _) q622 :);
     (Tropic.Step.cmp_link _ _ _ _ q612 (Tropic.Step.cmp_link _ _ _ _ q586 q121) q623 :) :); have q627 := (fun (q613 : ¬Tropic.Cmp q12 q53 q32 q16) => have q615 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) q613 :); have q616 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) q615 2 :); have q619 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 55 31)) q614 _ (Tropic.Lin.plus _ _ _ _ _ q616 _ q618) :); (Tropic.Lin.finish q12 q41 true q32 true (Tropic.Pack.spot (Nat.pow 55 30)) (Tropic.spot_intro q12 q41 30 q32 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 28)) (Tropic.Pack.spot (Nat.pow 55 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 30)) (Tropic.Pack.spot (Nat.pow 55 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 31)) (Tropic.Pack.spot (Nat.pow 55 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5)))) 2))) (Tropic.Pack.spot (Nat.pow 55 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 31)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 4))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q621 _ q619) 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q625 :) :);
     have q628 := (Tropic.Step.cmp_link _ _ _ _ q612 (Tropic.Step.cmp_link _ _ _ _ q586 q121) :); have q629 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 30 q32 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl)
     (Classical.byContradiction q627) q628 (Tropic.Mag.rootMark q12 q53) :); have q630 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 32 q34 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 30 q32 55 rfl rfl) q612
     (Tropic.Step.cmp_link _ _ _ _ q586 q121) (Tropic.Mag.rootMark q12 q53) :); have q631 := (Tropic.Mag.plus _ _ _ _ q590 _ (Tropic.Mag.plus _ _ _ _ q629 _ q630) :); have q632 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q538 q589 _ q631 (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q632 :) :);
     have q634 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 30 q32 55 rfl rfl) q633 :); have q670 := (fun (q638 : Tropic.Cmp q12 q53 q34 q13) => have q667 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _
     (@Tropic.Mag.weak q12 q41 q28 q53 q8 _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q34 _ (Tropic.spot_intro q12 q41 32 q34 55 rfl rfl) q586 q121 (Tropic.Mag.twoMark q12 q28)) _ (@Tropic.Mag.weak q12 q41 q28 q53 q34 _
     (Tropic.spot_intro q12 q41 32 q34 55 rfl rfl) q13 _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q638 (Tropic.Step.cmp_link _ _ _ _ q586 q121) (Tropic.Mag.twoMark q12 q28))) _ (@Tropic.Mag.plus q12 q41 q28 _
     (@Tropic.Mag.weak q12 q41 q28 q53 q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q495 q125 (Tropic.Mag.twoMark q12 q28)) _ (@Tropic.Mag.plus q12 q41 q28 _
     (@Tropic.Mag.weak q12 q41 q28 q53 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q6 _ (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) q507 (Tropic.Step.cmp_link _ _ _ _ q495 q125) (Tropic.Mag.twoMark q12 q28)) _
     (@Tropic.Mag.weak q12 q41 q28 q53 q6 _ (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) q5 _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q517 q521 (Tropic.Mag.twoMark q12 q28)))) :); have q668 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.ofUnit q12 q41 q28 _ (Tropic.Mag.negUnit _ _ _ q65)) _ (@Tropic.Mag.ofUnit q12 q41 q28 _ q62)) _ (@Tropic.Mag.plus q12 q41 q28 _ q196 _
     (@Tropic.Mag.weak q12 q41 q28 q28 q5 _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q26 _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) q94 (Tropic.Step.cmp_link _ _ _ _ q517 q521) (Tropic.Mag.rootMark q12 q28)))) _ q667 :);
     have q669 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) (Tropic.Step.cmp_link _ q53 _ _ q666 q574) _ q668
     (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q669 :) :); have q671 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q670 :); have q672 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.spot (Nat.pow 55 12)) q671 2 :); have q673 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 9)) q637 _ q672 :); have q678 := (Tropic.Lin.plus _ _ _ _ _ q673 _ (Tropic.Lin.plus _ _ _ _ _ q675 _ q677) :);
     have q682 := (fun (q680 : Tropic.Good q12 true true q34) => have q681 := (Tropic.Step.sign_zero _ q34 (Tropic.Op.maxX q12 q18 q19) q680 :); (Tropic.Step.cmp_link _ _ _ _ q586 q121 q681 :) :); have q684 := (fun
     (q601 : ¬Tropic.Cmp q12 q53 q34 q33) => have q635 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 31 q33 55 rfl rfl) q601 :); have q636 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 30))) q634 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 31))) q635 :); have q679 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q611 _ q636) _ q678 :); (Tropic.Lin.finish q12 q41 true q34 true (Tropic.Pack.spot
     (Nat.pow 55 32)) (Tropic.spot_intro q12 q41 32 q34 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 28)) (Tropic.Pack.spot (Nat.pow 55 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 30)) (Tropic.Pack.spot (Nat.pow 55 29)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 31)) (Tropic.Pack.spot (Nat.pow 55 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 11))
     (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 13)) (Tropic.Pack.spot
     (Nat.pow 55 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.spot (Nat.pow 55 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot (Nat.pow 55 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 10)))) 2))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 31)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 12)) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))) 2)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16))) 2)))) q679 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q682 :) :); have q687 := (fun (q600 : Tropic.Good q12 true true q33) =>
     have q685 := (Tropic.Step.sign_zero _ q33 (@Tropic.Op.maxY q12 q14 _) q600 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q684) (Tropic.Step.cmp_link _ _ _ _ q586 q121) q685 :) :); have q689 := (fun
     (q591 : ¬Tropic.Cmp q12 q53 q33 q16) => have q593 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) q591 :); have q594 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 4))) q593 2 :); have q597 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 30)) q592 _ (Tropic.Lin.plus _ _ _ _ _ q594 _ q596) :); (Tropic.Lin.finish q12 q41 true q33 true (Tropic.Pack.spot (Nat.pow 55 31))
     (Tropic.spot_intro q12 q41 31 q33 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 28)) (Tropic.Pack.spot (Nat.pow 55 29)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 30)) (Tropic.Pack.spot (Nat.pow 55 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 31)) (Tropic.Pack.spot (Nat.pow 55 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5))))) (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5)))) 2))) (Tropic.Pack.spot (Nat.pow 55 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 30))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q599 _ q597) 0
     (@Tropic.checked q12 q41 _ 55 rfl rfl) q687 :) :); have q690 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q684) (Tropic.Step.cmp_link _ _ _ _ q586 q121) :); have q691 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 31 q33 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) (Classical.byContradiction q689) q690 (Tropic.Mag.rootMark q12 q53) :); have q692 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 32 q34 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 31 q33 55 rfl rfl) (Classical.byContradiction q684) (Tropic.Step.cmp_link _ _ _ _ q586 q121) (Tropic.Mag.rootMark q12 q53) :);
     have q693 := (Tropic.Mag.plus _ _ _ _ q590 _ (Tropic.Mag.plus _ _ _ _ q691 _ q692) :); have q694 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) _ _
     (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q538 q589 _ q693 (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q694 :) :); have q696 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q12 q41 32 q34 55 rfl rfl) q695 :); have q697 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 32))) q696 (Tropic.Pack.spot (Nat.pow 55 9)) q438 :); have q699 := (fun
     (q580 : ¬Tropic.Good q12 true true q8) => Tropic.Lin.finish q12 q41 true q8 true (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2))))) 2) (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1))))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot
     (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 10)))))))) (Tropic.Pack.spot (Nat.pow 55 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 32))) (Tropic.Pack.spot (Nat.pow 55 9)))) (Tropic.Lin.plus _ _ _ _ _ q585 _ q697) 1
     (@Tropic.checked q12 q41 _ 55 rfl rfl) q580 :); have q702 := (fun (q579 : Tropic.Good q12 true false q8) => have q700 := (Tropic.Step.sign_zero _ _ q579 (Classical.byContradiction q699) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q60) q58 (Tropic.Step.prod_right q12 q7 q8 q9 rfl q700) :) :); (Tropic.Lin.finish q12 q41 true q8 false (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot
     (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 11)) (Tropic.Pack.spot (Nat.pow 55 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 13)) (Tropic.Pack.spot (Nat.pow 55 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16))
     (Tropic.Pack.spot (Nat.pow 55 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16)))))) q578 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q702 :) :); have q715 := (fun (q712 : Tropic.Good q12 true true q6) => have q713 := (Tropic.Step.sign_zero q12 q6 (@And.left _ _
     (@Normal.htail_bounds q5 a)) q712 :); (Tropic.Step.cmp_link _ _ _ _ q507 (Tropic.Step.cmp_link _ _ _ _ q495 q125) q713 :) :); have q717 := (fun (q708 : ¬Tropic.Promo q12 true q6 q7) => have q709 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q708 :); have q710 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 2)) q489 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 22))) q709 :); have q711 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q12 q41 _ q6 _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q6 _ (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) q7 _
     (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) rfl))) _ q710 :); (Tropic.Lin.finish q12 q41 true q6 true (Tropic.Pack.spot (Nat.pow 55 1)) (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 2)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 22))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 2)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 22))))) q711 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q715 :) :); have q718 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q717) :); have q719 := (Tropic.Mag.weak _ _ _ q53 _ _
     (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q718 q521 (Tropic.Mag.rootMark q12 q53) :); have q722 := (fun (q516 : Tropic.Promo q12 true q4 q5) =>
     have q705 := (Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.promo_cmp _ _ _ _ q516) (Tropic.Step.cmp_link _ _ _ _ q495 q125) :); have q706 := (Tropic.Mag.weak _ _ _ q53 _ _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) _ _
     (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q516) (Tropic.Step.cmp_link _ _ _ _ q495 q125) (Tropic.Mag.rootMark q12 q53) :); have q720 := (Tropic.Mag.plus _ _ _ _ q706 _
     (Tropic.Mag.plus _ _ _ _ q707 _ q719) :); have q721 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) q704 q705 _ q720
     (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q721 :) :); have q723 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q722 :); have q739 := (fun
     (q736 : Tropic.Promo q12 false q4 q5) => have q737 := (Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.promo_cmp _ _ _ _ q736) (Tropic.Step.cmp_link _ _ _ _ q495 q125) :); have q738 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) q704 q737 _ (@Tropic.Mag.plus q12 q41 q53 _ (@Tropic.Mag.weak q12 q41 q53 q53 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q5 _
     (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q736) (Tropic.Step.cmp_link _ _ _ _ q495 q125) (Tropic.Mag.rootMark q12 q53)) _ (Tropic.Mag.plus _ _ _ _ q707 _ q719))
     (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q738 :) :); have q740 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q739 :); have q803 := (fun
     (q801 : ¬Tropic.Good q12 true false q7) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q717) (Tropic.Step.sign_cover _ _ q801) :); have q812 := (fun (q761 : Tropic.Promo q12 false q4 q13) =>
     have q763 := (Tropic.Step.sign_cover _ _ (Tropic.Step.promo_sign _ _ _ _ q761) :); have q764 := (fun (q762 : Tropic.Promo q12 true q8 q13) => Tropic.Step.promo_sign _ _ _ _ q762 q763 :); have q765 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q764 :); have q766 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 32)) q460 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12))) q765 :);
     have q768 := (Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.promo_cmp _ _ _ _ q761) (Tropic.Step.cmp_link _ _ _ _ q495 q125) :); have q769 := (Tropic.Mag.strong _ _ q28 _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _
     (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) q768 :); have q770 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.ofUnit q12 q41 q28 _ (Tropic.Mag.negUnit _ _ _ q65)) _
     (@Tropic.Mag.ofUnit q12 q41 q28 _ q62)) _ (Tropic.Mag.plus _ _ _ _ q196 _ q769) :); have q783 := (fun (q775 : Tropic.Good q12 false false q35) => have q779 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _
     (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) (Tropic.Step.of_zero _ _ true q775) :); have q781 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) q779 (Tropic.Pack.spot (Nat.pow 55 13)) q780 :);
     (Tropic.Lin.finish q12 q41 true q13 false (Tropic.Pack.spot (Nat.pow 55 12)) (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 11)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 13)) (Tropic.Pack.spot (Nat.pow 55 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 14))))))) (Tropic.Pack.spot (Nat.pow 55 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) (Tropic.Pack.spot (Nat.pow 55 13)))) (Tropic.Lin.plus _ _ _ _ _ q778 _ q781) 1
     (@Tropic.checked q12 q41 _ 55 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q761) :) :); have q784 := (Tropic.Step.of_zero _ q24 true (Tropic.Op.maxComp q12 q13 q22 q783) :); have q785 := (Tropic.Lin.ofGood _ _ _ q35 _ _ _
     (Tropic.spot_intro q12 q41 13 q24 55 rfl rfl) q784 :); have q789 := (fun (q787 : Tropic.Good q12 true true q35) => Tropic.Lin.finish q12 q41 true q13 false (Tropic.Pack.spot (Nat.pow 55 12))
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 11)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 13)) (Tropic.Pack.spot (Nat.pow 55 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))))) (Tropic.Pack.spot (Nat.pow 55 8))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 33))) (Tropic.Pack.spot (Nat.pow 55 13)))) (@Tropic.Lin.plus q12 q41 _ q13 _ q778 _ (@Tropic.Lin.plus q12 q41 _ q13 _ (@Tropic.Lin.ofGood q12 q41 _ q13 _ q35 _
     (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q787) _ q780)) 1 (@Tropic.checked q12 q41 _ 55 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q761) :); have q791 := (fun (q772 : ¬Tropic.Promo q12 false q35 q13) =>
     have q773 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q772 :); have q774 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 12)) q773 2 :); have q786 := (Tropic.Lin.plus _ _ _ _ _ q774
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))) q785 :); (Tropic.Lin.finish q12 q41 true q35 true (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 11)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 13))
     (Tropic.Pack.spot (Nat.pow 55 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 12)) 2)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))))) (Tropic.Lin.plus _ _ _ _ _ q212 _ q786) 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q789 :) :); have q792 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q791) :);
     have q793 := (Tropic.Mag.weak _ _ _ q53 _ _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q792 q783 (Tropic.Mag.twoMark q12 q28) :); have q796 := (fun
     (q767 : Tropic.Cmp q12 q53 q8 q35) => have q771 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q767 q121 (Tropic.Mag.twoMark q12 q28) :);
     have q794 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q771 _ q793) _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.weak q12 q41 q28 q53 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q13 _
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q761) (Tropic.Step.cmp_link _ _ _ _ q495 q125) (Tropic.Mag.twoMark q12 q28)) _ (@Tropic.Mag.weak q12 q41 q28 q53 q7 _
     (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q495 q125 (Tropic.Mag.twoMark q12 q28))) :); have q795 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _
     (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) q768 _ (Tropic.Mag.plus _ _ _ _ q770 _ q794) (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q795 :) :);
     have q797 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q796 :); have q798 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) q797 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 16))) q483 :); have q799 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q459 _ q436) _ (Tropic.Lin.plus _ _ _ _ _ q766 _ q798) :); have q807 := (fun (q805 : ¬Tropic.Good q12 true true q8) =>
     Tropic.Lin.finish q12 q41 true q8 true (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot
     (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14))
     (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot (Nat.pow 55 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 10))))))) (Tropic.Pack.spot (Nat.pow 55 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16))))))
     (@Tropic.Lin.plus q12 q41 _ q8 _ (Tropic.Lin.plus _ _ _ _ _ q447 _ q436) _ (@Tropic.Lin.plus q12 q41 _ q8 _ (@Tropic.Lin.plus q12 q41 _ q8 _ q438 _ q765) _ q798)) 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q805 :);
     have q808 := (Tropic.Step.prod_sign q12 q7 q8 q9 rfl false true (Classical.byContradiction q803) (Classical.byContradiction q807) :); have q810 := (fun (q800 : Tropic.Good q12 true false q8) =>
     have q804 := (Tropic.Step.prod_sign q12 q7 q8 q9 rfl false false (Classical.byContradiction q803) q800 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q60) q58 (Tropic.Step.sign_zero _ _ q804 q808) :) :);
     (Tropic.Lin.finish q12 q41 true q8 false (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot
     (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14))
     (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot (Nat.pow 55 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16)))))) q799 0
     (@Tropic.checked q12 q41 _ 55 rfl rfl) q810 :) :); have q813 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q812 :); have q814 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 34))) q723 (Tropic.Pack.spot (Nat.pow 55 12)) q813 :); have q821 := (fun (q819 : Tropic.Cmp q12 q53 q4 q5) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q12 q41 q53 q53 q5 _
     (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q6 _ (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) q704 (@Tropic.Step.cmp_link q12 q53 q4 q5 q819 (Tropic.Step.cmp_link _ _ _ _ q495 q125)) _ (@Tropic.Mag.plus q12 q41 q53 _
     (@Tropic.Mag.weak q12 q41 q53 q53 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q5 _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q819 (Tropic.Step.cmp_link _ _ _ _ q495 q125) (Tropic.Mag.rootMark q12 q53)) _
     (Tropic.Mag.plus _ _ _ _ q707 _ q719)) (@Tropic.checked q12 q41 _ 55 rfl rfl)) :); have q903 := (fun (q815 : Tropic.Cmp q12 q53 q4 q36) => have q822 := (Tropic.Step.cmp_link _ _ _ _ q815 (Tropic.Step.cmp_link _ _ _ _ q495 q125) :);
     have q825 := (fun (q818 : Tropic.Promo q12 false q36 q5) => have q823 := (Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.promo_cmp _ _ _ _ q818) q822 :); have q824 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q821 q823 _ (@Tropic.Mag.plus q12 q41 q53 _ (@Tropic.Mag.weak q12 q41 q53 q53 q36 _ (Tropic.spot_intro q12 q41 35 q36 55 rfl rfl) q5 _
     (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q818) q822 (Tropic.Mag.rootMark q12 q53)) _ (@Tropic.Mag.weak q12 q41 q53 q53 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q36 _
     (Tropic.spot_intro q12 q41 35 q36 55 rfl rfl) q815 (Tropic.Step.cmp_link _ _ _ _ q495 q125) (Tropic.Mag.rootMark q12 q53))) (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q824 :) :);
     have q826 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q825 :); have q827 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 34)) q826 2 :); have q830 := (Tropic.Step.of_zero _ q37 true
     (@Tropic.Op.maxComp q12 q2 _ q822) :); have q831 := (Tropic.Lin.ofGood _ _ _ q36 _ _ _ (Tropic.spot_intro q12 q41 39 q37 55 rfl rfl) q830 :); have q837 := (fun (q834 : Tropic.Good q12 true true q36) =>
     have q835 := (Tropic.Step.sign_zero _ q36 (@Tropic.Op.maxX q12 q2 _) q834 :); (Tropic.Step.cmp_link _ _ _ _ q815 (Tropic.Step.cmp_link _ _ _ _ q495 q125) q835 :) :); have q839 := (fun (q817 : Tropic.Good q12 false false q13) =>
     have q828 := (Tropic.Lin.ofGood _ _ _ q36 _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) (Tropic.Step.of_zero q12 q13 true q817) :); have q829 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 12))) q828 2 :); have q832 := (Tropic.Lin.plus _ _ _ _ _ q829 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 39))) q831 :); have q833 := (Tropic.Lin.plus _ _ _ _ _ q307 _ (Tropic.Lin.plus _ _ _ _ _ q827 _ q832) :);
     (Tropic.Lin.finish q12 q41 true q36 true (Tropic.Pack.spot (Nat.pow 55 35)) (Tropic.spot_intro q12 q41 35 q36 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 12)) (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 37))
     (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 35)) (Tropic.Pack.spot (Nat.pow 55 36)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 38))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 39)) (Tropic.Pack.spot (Nat.pow 55 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 38))))))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 34)) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12))) 2)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 39)))))) q833 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q837 :) :); have q840 := (Tropic.Mag.strong _ _ q28 _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _
     (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) q839 :); have q841 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.ofUnit q12 q41 q28 _ (Tropic.Mag.negUnit _ _ _ q65)) _
     (@Tropic.Mag.ofUnit q12 q41 q28 _ q62)) _ (Tropic.Mag.plus _ _ _ _ q196 _ q840) :); have q849 := (fun (q843 : ¬Tropic.Promo q12 true q36 q13) => have q844 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q843 :); have q845 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12))) q844 2 :); have q846 := (Tropic.Lin.plus _ _ _ _ _ q845 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 39))) q831 :); have q847 := (Tropic.Lin.plus _ _ _ _ _ q307 _ (Tropic.Lin.plus _ _ _ _ _ q827 _ q846) :); (Tropic.Lin.finish q12 q41 true q36 true (Tropic.Pack.spot (Nat.pow 55 35))
     (Tropic.spot_intro q12 q41 35 q36 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 12)) (Tropic.Pack.spot
     (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 37)) (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 35)) (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 38))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 39)) (Tropic.Pack.spot (Nat.pow 55 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 38)))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 34)) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12))) 2) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 39)))))) q847 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q837 :) :); have q850 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q849) :); have q851 := (Tropic.Mag.weak _ _ _ q53 _ _
     (Tropic.spot_intro q12 q41 35 q36 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q850 q822 (Tropic.Mag.twoMark q12 q28) :); have q854 := (fun (q816 : Tropic.Cmp q12 q53 q8 q13) =>
     have q842 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q816 q121 (Tropic.Mag.twoMark q12 q28) :); have q852 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q842 _ q851) _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.weak q12 q41 q28 q53 q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q495 q125
     (Tropic.Mag.twoMark q12 q28)) _ (@Tropic.Mag.weak q12 q41 q28 q53 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q36 _ (Tropic.spot_intro q12 q41 35 q36 55 rfl rfl) q815 (Tropic.Step.cmp_link _ _ _ _ q495 q125)
     (Tropic.Mag.twoMark q12 q28))) :); have q853 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) q839 _
     (Tropic.Mag.plus _ _ _ _ q841 _ q852) (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q853 :) :); have q855 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q854 :);
     have q856 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 32)) q460 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12))) q855 :); have q866 := (fun (q860 : ¬Tropic.Good q12 true false q13) =>
     have q861 := (Tropic.Lin.ofGood _ _ true q36 true _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) (Tropic.Step.sign_cover _ _ q860) :); have q862 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 12))) q861 2 :); have q863 := (Tropic.Lin.plus _ _ _ _ _ q862 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 39))) q831 :); have q864 := (Tropic.Lin.plus _ _ _ _ _ q307 _ (Tropic.Lin.plus _ _ _ _ _ q827 _ q863) :);
     (Tropic.Lin.finish q12 q41 true q36 true (Tropic.Pack.spot (Nat.pow 55 35)) (Tropic.spot_intro q12 q41 35 q36 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 12)) (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 37))
     (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 35)) (Tropic.Pack.spot (Nat.pow 55 36)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 38))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 39)) (Tropic.Pack.spot (Nat.pow 55 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 38))))))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 34)) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12))) 2)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 39)))))) q864 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q837 :) :); have q868 := (fun (q859 : Tropic.Promo q12 false q35 q13) => Tropic.Step.promo_sign _ _ _ _ q859
     (Classical.byContradiction q866) :); have q869 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q868 :); have q870 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 12)) q869 2 :);
     have q877 := (fun (q857 : ¬Tropic.Good q12 false false q35) => have q871 := (Tropic.Step.of_zero _ q24 true (Tropic.Op.maxComp q12 q13 q22 q857) :); have q872 := (Tropic.Lin.ofGood _ _ _ q35 _ _ _
     (Tropic.spot_intro q12 q41 13 q24 55 rfl rfl) q871 :); have q873 := (Tropic.Lin.plus _ _ _ _ _ q870 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))) q872 :); have q875 := (fun (q858 : ¬Tropic.Good q12 true true q35) =>
     Tropic.Lin.finish q12 q41 true q35 true (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 11)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33))
     (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 13)) (Tropic.Pack.spot (Nat.pow 55 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 14)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 12)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13)))))
     (Tropic.Lin.plus _ _ _ _ _ q212 _ q873) 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q858 :); have q876 := (Tropic.Step.sign_zero _ q35 (Tropic.Op.maxX q12 q13 q22) (Classical.byContradiction q875) :); (q857 q876 :) :);
     have q878 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q877) :); have q879 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q878 :); have q880 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) q879 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16))) q483 :); have q881 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q459 _ q436) _
     (Tropic.Lin.plus _ _ _ _ _ q856 _ q880) :); have q888 := (fun (q885 : Tropic.Promo q12 true q8 q13) => have q886 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.weak q12 q41 q28 q53 q8 _
     (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q13 _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) (@Tropic.Step.promo_cmp q12 q8 q13 _ q885) q121 (Tropic.Mag.twoMark q12 q28)) _ q851) _ (@Tropic.Mag.plus q12 q41 q28 _
     (@Tropic.Mag.weak q12 q41 q28 q53 q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q495 q125 (Tropic.Mag.twoMark q12 q28)) _ (@Tropic.Mag.weak q12 q41 q28 q53 q4 _
     (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q36 _ (Tropic.spot_intro q12 q41 35 q36 55 rfl rfl) q815 (Tropic.Step.cmp_link _ _ _ _ q495 q125) (Tropic.Mag.twoMark q12 q28))) :); have q887 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) q839 _ (Tropic.Mag.plus _ _ _ _ q841 _ q886) (@Tropic.checked q12 q41 _ 55 rfl rfl) :);
     (Tropic.Mag.finish _ _ q887 :) :); have q889 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q888 :); have q890 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 9)) q438 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 12))) q889 :); have q893 := (fun (q891 : Tropic.Cmp q12 q53 q8 q35) => Tropic.Step.cmp_link _ _ _ _ q891 q121 (Classical.byContradiction q877) :); have q894 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q893 :); have q895 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) q894 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16))) q483 :);
     have q896 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q447 _ q436) _ (Tropic.Lin.plus _ _ _ _ _ q890 _ q895) :); have q898 := (fun (q884 : ¬Tropic.Good q12 true true q8) => Tropic.Lin.finish q12 q41 true q8 true
     (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot
     (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.spot (Nat.pow 55 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot (Nat.pow 55 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10)))))))
     (Tropic.Pack.spot (Nat.pow 55 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16)))))) q896 0
     (@Tropic.checked q12 q41 _ 55 rfl rfl) q884 :); have q899 := (Tropic.Step.prod_sign q12 q7 q8 q9 rfl false true (Classical.byContradiction q803) (Classical.byContradiction q898) :); have q901 := (fun
     (q882 : Tropic.Good q12 true false q8) => have q883 := (Tropic.Step.prod_sign q12 q7 q8 q9 rfl false false (Classical.byContradiction q803) q882 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q60) q58
     (Tropic.Step.sign_zero _ _ q883 q899) :) :); (Tropic.Lin.finish q12 q41 true q8 false (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot
     (Nat.pow 55 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 16)))))) q881 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q901 :) :); have q904 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 35 q36 55 rfl rfl) q903 :); have q905 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 35))) q904 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 42))) (@Tropic.Lin.ofGood q12 q41 _ q4 _ _ _ q350 q351) :); have q913 := (fun (q760 : ¬Tropic.Cmp q12 q53 q4 q27) =>
     have q906 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 19 q27 55 rfl rfl) q760 :); have q907 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 19))) q906 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 43))) (@Tropic.Lin.ofGood q12 q41 _ q4 _ _ _ q353 q354) :); have q908 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q99 _ q814) _ (Tropic.Lin.plus _ _ _ _ _ q905 _ q907) :);
     (Tropic.Lin.finish q12 q41 true q4 true (Tropic.Pack.spot (Nat.pow 55 2)) (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 12)) (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 35)) (Tropic.Pack.spot
     (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 38))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 38)) (Tropic.Pack.spot (Nat.pow 55 40))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 41)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 42)) (Tropic.Pack.spot (Nat.pow 55 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 43)) (Tropic.Pack.spot (Nat.pow 55 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 40))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34))) (Tropic.Pack.spot
     (Nat.pow 55 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 42)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 19)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 43)))))) q908 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q911 :) :); have q914 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) _ _
     (Tropic.spot_intro q12 q41 19 q27 55 rfl rfl) (Classical.byContradiction q913) (Tropic.Step.cmp_link _ _ _ _ q495 q125) (Tropic.Mag.twoMark q12 q225) :); have q985 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 3))) q920 (Tropic.Pack.spot (Nat.pow 55 12)) q813 :); have q1000 := (fun (q729 : Tropic.Promo q12 true q8 q13) => have q742 := (Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.promo_cmp _ _ _ _ q729) q121 :);
     have q745 := (Tropic.Mag.weak _ _ _ q53 _ _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q729) q121 (Tropic.Mag.twoMark q12 q28) :); have q749 := (fun
     (q741 : Tropic.Promo q12 false q4 a) => have q743 := (Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.promo_cmp _ _ _ _ q741) (Tropic.Step.cmp_link _ _ _ _ q495 q125) :); have q744 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 44 a 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) ma q743 (Tropic.Mag.rootMark q12 q28) :); have q746 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q744 _ q745) _
     (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.weak q12 q41 q28 q53 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) a _ (Tropic.spot_intro q12 q41 44 a 55 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q741)
     (Tropic.Step.cmp_link _ _ _ _ q495 q125) (Tropic.Mag.twoMark q12 q28)) _ (@Tropic.Mag.weak q12 q41 q28 q53 q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q495 q125
     (Tropic.Mag.twoMark q12 q28))) :); have q747 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.ofUnit q12 q41 q28 _ (Tropic.Mag.negUnit _ _ _ q65)) _ q197) _ q746 :); have q748 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) q742 _ q747 (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q748 :) :);
     have q750 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 44 a 55 rfl rfl) q749 :); have q752 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 44)) q750 (Tropic.Pack.spot (Nat.pow 55 30)) q751 :);
     have q753 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 34)) q740 _ q752 :); have q755 := (Tropic.Mag.strong _ _ q225 _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) s) q742 :); have q756 := (Tropic.Mag.weak _ _ _ q53 _ _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q729) q121
     (Tropic.Mag.twoMark q12 q225) :); have q915 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q225 _ (@Tropic.Mag.weak q12 q41 q225 q53 q27 _ (Tropic.spot_intro q12 q41 19 q27 55 rfl rfl) _ _
     (@Tropic.spot_intro q12 q41 24 _ 55 rfl rfl) (Tropic.Step.cost_lb q12 q27) (Tropic.Step.cmp_z _ _ _ _ q134) (Tropic.Mag.twoMark q12 q225)) _ q756) _ (Tropic.Mag.plus _ _ _ _ q759 _ q914) :);
     have q916 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) q742 _ (Tropic.Mag.plus _ _ _ _ q234 _ q915)
     (@Tropic.checked q12 q41 _ 55 rfl rfl) :); have q918 := (fun (q754 : Tropic.Cmp q12 q53 q4 q16) => have q757 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q755 _ q756) _ (@Tropic.Mag.plus q12 q41 q225 _
     (@Tropic.Mag.weak q12 q41 q225 q53 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q16 _ (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) q754 (Tropic.Step.cmp_link _ _ _ _ q495 q125) (Tropic.Mag.twoMark q12 q225)) _
     (@Tropic.Mag.weak q12 q41 q225 q53 q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q495 q125 (Tropic.Mag.twoMark q12 q225))) :); have q758 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ q54 q114 q58 _ (Tropic.Mag.plus _ _ _ _ q207 _ q757) (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q758 q916) :) :);
     have q919 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) q918 :); have q922 := (Tropic.Mag.strong _ _ q28 _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _
     (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) q742 :); have q926 := (fun (q921 : Tropic.Cmp q12 q53 q4 q13) => have q923 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q922 _ q745) _
     (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.weak q12 q41 q28 q53 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q13 _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q921 (Tropic.Step.cmp_link _ _ _ _ q495 q125)
     (Tropic.Mag.twoMark q12 q28)) _ (@Tropic.Mag.weak q12 q41 q28 q53 q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q495 q125 (Tropic.Mag.twoMark q12 q28))) :);
     have q924 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.ofUnit q12 q41 q28 _ (Tropic.Mag.negUnit _ _ _ q65)) _ q197) _ q923 :); have q925 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) q742 _ q924 (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q925 :) :);
     have q927 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q926 :); have q928 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))) q920 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 12))) q927 :); have q929 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) q919 _ q928 :); have q941 := (fun (q939 : ¬Tropic.Good q12 true false q13) =>
     Tropic.Step.promo_sign _ _ _ _ q729 (Tropic.Step.sign_cover _ _ q939) :); have q943 := (fun (q938 : Tropic.Promo q12 false q37 q13) => Tropic.Step.promo_sign _ _ _ _ q938 (Classical.byContradiction q941) :);
     have q944 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q943 :); have q945 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 12)) q944 2 :); have q965 := (fun
     (q930 : Tropic.Cmp q12 q53 q4 q37) => have q948 := (fun (q946 : ¬Tropic.Good q12 false false q36) => Tropic.Step.cmp_link _ _ _ _ q930 (Tropic.Step.cmp_link _ _ _ _ q495 q125) (@Tropic.Op.maxComp q12 q2 _ q946) :);
     have q949 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q948) :); have q950 := (Tropic.Lin.ofGood _ _ _ q37 _ _ _ (Tropic.spot_intro q12 q41 35 q36 55 rfl rfl) q949 :); have q951 := (Tropic.Lin.plus _ _ _ _ _ q945
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 35))) q950 :); have q956 := (fun (q953 : Tropic.Good q12 true true q37) => have q954 := (Tropic.Step.sign_zero _ q37 (@Tropic.Op.maxY q12 q2 _) q953 :); (Tropic.Step.cmp_link _ _ _ _ q930
     (Tropic.Step.cmp_link _ _ _ _ q495 q125) q954 :) :); have q958 := (fun (q931 : ¬Tropic.Cmp q12 q53 q37 q5) => have q936 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q931 :);
     have q937 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34))) q936 2 :); have q952 := (Tropic.Lin.plus _ _ _ _ _ q935 _ (Tropic.Lin.plus _ _ _ _ _ q937 _ q951) :); (Tropic.Lin.finish q12 q41 true q37 true
     (Tropic.Pack.spot (Nat.pow 55 39)) (Tropic.spot_intro q12 q41 39 q37 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 12)) (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 37)) (Tropic.Pack.spot
     (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 35)) (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 38)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 39)) (Tropic.Pack.spot (Nat.pow 55 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 38))))))) (Tropic.Pack.spot
     (Nat.pow 55 8))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 12)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 35)))))) q952 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q956 :) :); have q959 := (Tropic.Step.cmp_link _ _ _ _ q930 (Tropic.Step.cmp_link _ _ _ _ q495 q125) :); have q960 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q958) q959 :); have q961 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) q94 q960 (Tropic.Mag.rootMark q12 q28) :);
     have q962 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.ofUnit q12 q41 q28 _ (Tropic.Mag.negUnit _ _ _ q65)) _ (@Tropic.Mag.ofUnit q12 q41 q28 _ q62)) _ (Tropic.Mag.plus _ _ _ _ q196 _ q961) :);
     have q963 := (Tropic.Mag.plus _ _ _ _ q962 _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.plus q12 q41 q28 _ q745 _ (@Tropic.Mag.weak q12 q41 q28 q53 q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q4 _
     (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q495 q125 (Tropic.Mag.twoMark q12 q28))) _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.weak q12 q41 q28 q53 q37 _ (Tropic.spot_intro q12 q41 39 q37 55 rfl rfl) q5 _
     (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) (Classical.byContradiction q958) q959 (Tropic.Mag.twoMark q12 q28)) _ (@Tropic.Mag.weak q12 q41 q28 q53 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q37 _
     (Tropic.spot_intro q12 q41 39 q37 55 rfl rfl) q930 (Tropic.Step.cmp_link _ _ _ _ q495 q125) (Tropic.Mag.twoMark q12 q28)))) :); have q964 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _
     (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) q742 _ q963 (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q964 :) :); have q966 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q12 q41 39 q37 55 rfl rfl) q965 :); have q980 := (fun (q974 : Tropic.Promo q12 true q4 a) => have q975 := (Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.promo_cmp _ _ _ _ q974)
     (Tropic.Step.cmp_link _ _ _ _ q495 q125) :); have q976 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 44 a 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) ma q975 (Tropic.Mag.rootMark q12 q28) :);
     have q977 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q976 _ q745) _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.weak q12 q41 q28 q53 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) a _
     (Tropic.spot_intro q12 q41 44 a 55 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q974) (Tropic.Step.cmp_link _ _ _ _ q495 q125) (Tropic.Mag.twoMark q12 q28)) _ (@Tropic.Mag.weak q12 q41 q28 q53 q7 _
     (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q495 q125 (Tropic.Mag.twoMark q12 q28))) :); have q978 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _
     (@Tropic.Mag.ofUnit q12 q41 q28 _ (Tropic.Mag.negUnit _ _ _ q65)) _ q197) _ q977 :); have q979 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) s) q742 _ q978 (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q979 :) :); have q981 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 44 a 55 rfl rfl) q980 :);
     have q983 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 44))) q981 (Tropic.Pack.spot (Nat.pow 55 31)) q982 :); have q984 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 34))) q723 _ q983 :); have q986 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) q919 _ q985 :); have q992 := (fun (q967 : ¬Tropic.Cmp q12 q53 q4 q38) =>
     have q987 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 46 q38 55 rfl rfl) q967 :); have q988 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 46))) q987 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 42))) (@Tropic.Lin.ofGood q12 q41 _ q4 _ _ _ q350 q351) :); have q989 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 35))) q904 _ q988 :);
     have q990 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q973 _ q984) _ (Tropic.Lin.plus _ _ _ _ _ q986 _ q989) :); (Tropic.Lin.finish q12 q41 true q4 true (Tropic.Pack.spot (Nat.pow 55 2))
     (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 29)) (Tropic.Pack.spot (Nat.pow 55 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 44))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 28)) (Tropic.Pack.spot (Nat.pow 55 29))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 31)) (Tropic.Pack.spot (Nat.pow 55 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 12)) (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 35)) (Tropic.Pack.spot
     (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 38))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 46)) (Tropic.Pack.spot (Nat.pow 55 45))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 40)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 38)) (Tropic.Pack.spot (Nat.pow 55 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 41)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 42)) (Tropic.Pack.spot (Nat.pow 55 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))))))) (Tropic.Pack.spot (Nat.pow 55 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 44))) (Tropic.Pack.spot (Nat.pow 55 31))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 3))) (Tropic.Pack.spot (Nat.pow 55 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 35))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 46))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 42))))))) q990 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q911 :) :); have q993 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q992) (Tropic.Step.cmp_link _ _ _ _ q495 q125) :);
     have q994 := (Tropic.Step.of_zero _ q40 true (Tropic.Op.maxComp q12 q3 q39 q993) :); have q995 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q12 q41 48 q40 55 rfl rfl) q994 :); have q996 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 48))) q995 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 42))) (@Tropic.Lin.ofGood q12 q41 _ q4 _ _ _ q350 q351) :); have q997 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 39))) q966 _ q996 :); have q998 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q735 _ q753) _ (Tropic.Lin.plus _ _ _ _ _ q929 _ q997) :); (Tropic.Lin.finish q12 q41 true q4 true (Tropic.Pack.spot
     (Nat.pow 55 2)) (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 29)) (Tropic.Pack.spot (Nat.pow 55 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 44)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 30)) (Tropic.Pack.spot (Nat.pow 55 29)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 12)) (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 37)) (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 39))
     (Tropic.Pack.spot (Nat.pow 55 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 38)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 47)) (Tropic.Pack.spot (Nat.pow 55 45))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 48)) (Tropic.Pack.spot (Nat.pow 55 47))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 40)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 38)) (Tropic.Pack.spot (Nat.pow 55 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 41)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 42))
     (Tropic.Pack.spot (Nat.pow 55 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 34))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 44)) (Tropic.Pack.spot (Nat.pow 55 30))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 39))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 48))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 42))))))) q998 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q911 :) :); have q1001 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q1000 :);
     have q1002 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 32)) q460 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12))) q1001 :); have q1015 := (fun (q728 : ¬Tropic.Cmp q12 q53 q8 q35) =>
     have q1003 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q728 :); have q1004 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) q1003 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 16))) q483 :); have q1005 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q459 _ q436) _ (Tropic.Lin.plus _ _ _ _ _ q1002 _ q1004) :); have q1010 := (fun (q1008 : ¬Tropic.Good q12 true true q8) =>
     Tropic.Lin.finish q12 q41 true q8 true (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot
     (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14))
     (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot (Nat.pow 55 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 10))))))) (Tropic.Pack.spot (Nat.pow 55 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16))))))
     (@Tropic.Lin.plus q12 q41 _ q8 _ (Tropic.Lin.plus _ _ _ _ _ q447 _ q436) _ (@Tropic.Lin.plus q12 q41 _ q8 _ (@Tropic.Lin.plus q12 q41 _ q8 _ q438 _ q1001) _ q1004)) 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q1008 :);
     have q1011 := (Tropic.Step.prod_sign q12 q7 q8 q9 rfl false true (Classical.byContradiction q803) (Classical.byContradiction q1010) :); have q1013 := (fun (q1006 : Tropic.Good q12 true false q8) =>
     have q1007 := (Tropic.Step.prod_sign q12 q7 q8 q9 rfl false false (Classical.byContradiction q803) q1006 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q60) q58 (Tropic.Step.sign_zero _ _ q1007 q1011) :) :);
     (Tropic.Lin.finish q12 q41 true q8 false (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot
     (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14))
     (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot (Nat.pow 55 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16)))))) q1005 0
     (@Tropic.checked q12 q41 _ 55 rfl rfl) q1013 :) :); have q1016 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1015) q121 :); have q1017 := (Tropic.Step.of_zero _ q24 true (Tropic.Op.maxComp q12 q13 q22 q1016) :);
     have q1018 := (Tropic.Lin.ofGood _ _ _ q35 _ _ _ (Tropic.spot_intro q12 q41 13 q24 55 rfl rfl) q1017 :); have q1023 := (fun (q1020 : Tropic.Good q12 true true q35) => have q1021 := (Tropic.Step.sign_zero _ q35
     (Tropic.Op.maxX q12 q13 q22) q1020 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1015) q121 q1021 :) :); have q1025 := (fun (q725 : ¬Tropic.Promo q12 false q35 q13) => have q726 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q725 :); have q727 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 12)) q726 2 :); have q1019 := (Tropic.Lin.plus _ _ _ _ _ q727 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 13))) q1018 :); (Tropic.Lin.finish q12 q41 true q35 true (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 11)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 13)) (Tropic.Pack.spot (Nat.pow 55 11)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 12)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 13))))) (Tropic.Lin.plus _ _ _ _ _ q212 _ q1019) 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q1023 :) :); have q1026 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1025) :); have q1032 := (fun
     (q724 : Tropic.Promo q12 false q4 a) => have q1027 := (Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.promo_cmp _ _ _ _ q724) (Tropic.Step.cmp_link _ _ _ _ q495 q125) :); have q1028 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 44 a 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) ma q1027 (Tropic.Mag.rootMark q12 q28) :); have q1029 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _
     (@Tropic.Mag.ofUnit q12 q41 q28 _ (Tropic.Mag.negUnit _ _ _ q65)) _ (@Tropic.Mag.ofUnit q12 q41 q28 _ q62)) _ (Tropic.Mag.plus _ _ _ _ q196 _ q1028) :); have q1030 := (Tropic.Mag.plus _ _ _ _ q1029 _ (@Tropic.Mag.plus q12 q41 q28 _
     (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.weak q12 q41 q28 q53 q8 _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q35 _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) (Classical.byContradiction q1015) q121
     (Tropic.Mag.twoMark q12 q28)) _ (@Tropic.Mag.weak q12 q41 q28 q53 q35 _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q13 _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q1026 q1016 (Tropic.Mag.twoMark q12 q28))) _
     (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.weak q12 q41 q28 q53 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) a _ (Tropic.spot_intro q12 q41 44 a 55 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q724)
     (Tropic.Step.cmp_link _ _ _ _ q495 q125) (Tropic.Mag.twoMark q12 q28)) _ (@Tropic.Mag.weak q12 q41 q28 q53 q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q495 q125
     (Tropic.Mag.twoMark q12 q28)))) :); have q1031 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s)
     (Tropic.Step.cmp_link _ q53 _ _ q1026 q1016) _ q1030 (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q1031 :) :); have q1033 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 44 a 55 rfl rfl) q1032 :);
     have q1034 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 44)) q1033 (Tropic.Pack.spot (Nat.pow 55 30)) q751 :); have q1035 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34))) q723 _ q1034 :);
     have q1037 := (Tropic.Mag.strong _ _ q225 _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) (Tropic.Step.cmp_link _ q53 _ _ q1026 q1016) :);
     have q1038 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) (Classical.byContradiction q1015) q121 (Tropic.Mag.twoMark q12 q225) :);
     have q1042 := (Tropic.Mag.plus _ _ _ _ q1041 _ (@Tropic.Mag.plus q12 q41 q225 _ (@Tropic.Mag.plus q12 q41 q225 _ q1038 _ (@Tropic.Mag.weak q12 q41 q225 q53 q35 _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q13 _
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q1026 q1016 (Tropic.Mag.twoMark q12 q225))) _ (Tropic.Mag.plus _ _ _ _ q759 _ q914)) :); have q1043 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _
     (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) (Tropic.Step.cmp_link _ q53 _ _ q1026 q1016) _ q1042 (@Tropic.checked q12 q41 _ 55 rfl rfl) :); have q1045 := (fun (q1036 : Tropic.Cmp q12 q53 q4 q16) =>
     have q1039 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1037 _ q1038) _ (@Tropic.Mag.plus q12 q41 q225 _ (@Tropic.Mag.weak q12 q41 q225 q53 q35 _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q13 _
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q1026 q1016 (Tropic.Mag.twoMark q12 q225)) _ (@Tropic.Mag.plus q12 q41 q225 _ (@Tropic.Mag.weak q12 q41 q225 q53 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q16 _
     (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) q1036 (Tropic.Step.cmp_link _ _ _ _ q495 q125) (Tropic.Mag.twoMark q12 q225)) _ q759)) :); have q1040 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ q54 q114 q58 _ (Tropic.Mag.plus _ _ _ _ q207 _ q1039) (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q1040 q1043) :) :);
     have q1046 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) q1045 :); have q1048 := (Tropic.Mag.strong _ _ q28 _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _
     (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) (Tropic.Step.cmp_link _ q53 _ _ q1026 q1016) :); have q1049 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.ofUnit q12 q41 q28 _
     (Tropic.Mag.negUnit _ _ _ q65)) _ (@Tropic.Mag.ofUnit q12 q41 q28 _ q62)) _ (Tropic.Mag.plus _ _ _ _ q196 _ q1048) :); have q1052 := (fun (q1047 : Tropic.Cmp q12 q53 q4 q13) => have q1050 := (Tropic.Mag.plus _ _ _ _ q1049 _
     (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.weak q12 q41 q28 q53 q8 _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q35 _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl)
     (Classical.byContradiction q1015) q121 (Tropic.Mag.twoMark q12 q28)) _ (@Tropic.Mag.weak q12 q41 q28 q53 q35 _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q13 _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q1026 q1016
     (Tropic.Mag.twoMark q12 q28))) _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.weak q12 q41 q28 q53 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q13 _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q1047
     (Tropic.Step.cmp_link _ _ _ _ q495 q125) (Tropic.Mag.twoMark q12 q28)) _ (@Tropic.Mag.weak q12 q41 q28 q53 q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q495 q125
     (Tropic.Mag.twoMark q12 q28)))) :); have q1051 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s)
     (Tropic.Step.cmp_link _ q53 _ _ q1026 q1016) _ q1050 (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q1051 :) :); have q1053 := (Tropic.Lin.ofSmall _ _ true _ false _ _
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q1052 :); have q1054 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))) q920 (Tropic.Pack.spot (Nat.pow 55 12)) q1053 :);
     have q1055 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) q1046 _ q1054 :); have q1063 := (fun (q1057 : Tropic.Promo q12 true q4 a) => have q1058 := (Tropic.Step.cmp_link _ q53 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q1057) (Tropic.Step.cmp_link _ _ _ _ q495 q125) :); have q1059 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 44 a 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) ma q1058
     (Tropic.Mag.rootMark q12 q28) :); have q1060 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.ofUnit q12 q41 q28 _ (Tropic.Mag.negUnit _ _ _ q65)) _ (@Tropic.Mag.ofUnit q12 q41 q28 _ q62)) _
     (Tropic.Mag.plus _ _ _ _ q196 _ q1059) :); have q1061 := (Tropic.Mag.plus _ _ _ _ q1060 _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.weak q12 q41 q28 q53 q8 _
     (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q35 _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) (Classical.byContradiction q1015) q121 (Tropic.Mag.twoMark q12 q28)) _ (@Tropic.Mag.weak q12 q41 q28 q53 q35 _
     (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q13 _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q1026 q1016 (Tropic.Mag.twoMark q12 q28))) _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.weak q12 q41 q28 q53 q4 _
     (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) a _ (Tropic.spot_intro q12 q41 44 a 55 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1057) (Tropic.Step.cmp_link _ _ _ _ q495 q125) (Tropic.Mag.twoMark q12 q28)) _
     (@Tropic.Mag.weak q12 q41 q28 q53 q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q495 q125 (Tropic.Mag.twoMark q12 q28)))) :); have q1062 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) (Tropic.Step.cmp_link _ q53 _ _ q1026 q1016) _ q1061 (@Tropic.checked q12 q41 _ 55 rfl rfl) :);
     (Tropic.Mag.finish _ _ q1062 :) :); have q1064 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 44 a 55 rfl rfl) q1063 :); have q1065 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 44))) q1064 (Tropic.Pack.spot (Nat.pow 55 31)) q982 :); have q1066 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34))) q723 _ q1065 :); have q1067 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 4))) q1046 _ q985 :); have q1073 := (fun (q1056 : ¬Tropic.Cmp q12 q53 q4 q38) => have q1068 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 46 q38 55 rfl rfl) q1056 :);
     have q1069 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 46))) q1068 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 42))) (@Tropic.Lin.ofGood q12 q41 _ q4 _ _ _ q350 q351) :);
     have q1070 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 35))) q904 _ q1069 :); have q1071 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q973 _ q1066) _
     (Tropic.Lin.plus _ _ _ _ _ q1067 _ q1070) :); (Tropic.Lin.finish q12 q41 true q4 true (Tropic.Pack.spot (Nat.pow 55 2)) (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 29)) (Tropic.Pack.spot (Nat.pow 55 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 44))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 28)) (Tropic.Pack.spot (Nat.pow 55 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 31)) (Tropic.Pack.spot (Nat.pow 55 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 12)) (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 34))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 35)) (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 38))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 46)) (Tropic.Pack.spot (Nat.pow 55 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 40)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 38))
     (Tropic.Pack.spot (Nat.pow 55 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 41)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 42)) (Tropic.Pack.spot (Nat.pow 55 41))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 2)))))))) (Tropic.Pack.spot (Nat.pow 55 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 44))) (Tropic.Pack.spot
     (Nat.pow 55 31))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))) (Tropic.Pack.spot (Nat.pow 55 12)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 35))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 42))))))) q1071 0
     (@Tropic.checked q12 q41 _ 55 rfl rfl) q911 :) :); have q1074 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1073) (Tropic.Step.cmp_link _ _ _ _ q495 q125) :); have q1075 := (Tropic.Step.of_zero _ q40 true
     (Tropic.Op.maxComp q12 q3 q39 q1074) :); have q1076 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q12 q41 48 q40 55 rfl rfl) q1075 :); have q1077 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 48))) q1076 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 42))) (@Tropic.Lin.ofGood q12 q41 _ q4 _ _ _ q350 q351) :); have q1078 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 35))) q904 _ q1077 :); have q1079 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q515 _ q1035) _ (Tropic.Lin.plus _ _ _ _ _ q1055 _ q1078) :); (Tropic.Lin.finish q12 q41 true q4 true (Tropic.Pack.spot
     (Nat.pow 55 2)) (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 29)) (Tropic.Pack.spot (Nat.pow 55 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 44)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 30)) (Tropic.Pack.spot (Nat.pow 55 29)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 12)) (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 35)) (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 38)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 47)) (Tropic.Pack.spot (Nat.pow 55 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 48)) (Tropic.Pack.spot (Nat.pow 55 47)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 40)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 38)) (Tropic.Pack.spot (Nat.pow 55 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 41))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 42)) (Tropic.Pack.spot (Nat.pow 55 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 44)) (Tropic.Pack.spot (Nat.pow 55 30))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))) (Tropic.Pack.spot (Nat.pow 55 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 35))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 48))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 42))))))) q1079 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q911 :) :); have q1082 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) q1081 :); have q1200 := (fun (q1197 : Tropic.Promo q12 false q4 q5) => have q1198 := (Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.promo_cmp _ _ _ _ q1197)
     (Tropic.Step.cmp_link _ _ _ _ q495 q125) :); have q1199 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q1183 q1198 _ (@Tropic.Mag.plus q12 q41 q53 _
     (@Tropic.Mag.weak q12 q41 q53 q53 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q5 _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1197) (Tropic.Step.cmp_link _ _ _ _ q495 q125)
     (Tropic.Mag.rootMark q12 q53)) _ q707) (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q1199 :) :); have q1201 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q1200 :);
     have q1256 := (fun (q500 : Tropic.Promo q12 true q8 q13) => have q1084 := (Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.promo_cmp _ _ _ _ q500) q121 :); have q1085 := (Tropic.Mag.strong _ _ q225 _ _ _
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) q1084 :); have q1086 := (Tropic.Mag.weak _ _ _ q53 _ _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) _ _
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q500) q121 (Tropic.Mag.twoMark q12 q225) :); have q1187 := (Tropic.Mag.strong _ _ q28 _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _
     (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) q1084 :); have q1188 := (Tropic.Mag.weak _ _ _ q53 _ _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q500) q121 (Tropic.Mag.twoMark q12 q28) :); have q1192 := (fun (q1186 : Tropic.Promo q12 false q4 q13) => have q1189 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1187 _ q1188) _
     (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.weak q12 q41 q28 q53 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q13 _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) (@Tropic.Step.promo_cmp q12 q4 q13 _ q1186)
     (Tropic.Step.cmp_link _ _ _ _ q495 q125) (Tropic.Mag.twoMark q12 q28)) _ (@Tropic.Mag.weak q12 q41 q28 q53 q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q495 q125
     (Tropic.Mag.twoMark q12 q28))) :); have q1190 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.ofUnit q12 q41 q28 _ (Tropic.Mag.negUnit _ _ _ q65)) _ q197) _ q1189 :);
     have q1191 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) q1084 _ q1190 (@Tropic.checked q12 q41 _ 55 rfl rfl) :);
     (Tropic.Mag.finish _ _ q1191 :) :); have q1193 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q1192 :); have q1206 := (fun (q1202 : Tropic.Promo q12 true q4 q13) =>
     have q1203 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1187 _ q1188) _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.weak q12 q41 q28 q53 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q13 _
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) (@Tropic.Step.promo_cmp q12 q4 q13 _ q1202) (Tropic.Step.cmp_link _ _ _ _ q495 q125) (Tropic.Mag.twoMark q12 q28)) _ (@Tropic.Mag.weak q12 q41 q28 q53 q7 _
     (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q495 q125 (Tropic.Mag.twoMark q12 q28))) :); have q1204 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _
     (@Tropic.Mag.ofUnit q12 q41 q28 _ (Tropic.Mag.negUnit _ _ _ q65)) _ q197) _ q1203 :); have q1205 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) s) q1084 _ q1204 (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q1205 :) :); have q1207 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q1206 :);
     have q1208 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 34)) q1201 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12))) q1207 :); have q1227 := (fun (q1089 : ¬Tropic.Cmp q12 q53 q4 q27) =>
     have q1212 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 19 q27 55 rfl rfl) q1089 :); have q1213 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 19))) q1212 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 43))) (@Tropic.Lin.ofGood q12 q41 _ q4 _ _ _ q353 q354) :); have q1216 := (fun (q1196 : ¬Tropic.Good q12 false false q36) => have q1209 := (Tropic.Step.of_zero _ q37 true
     (@Tropic.Op.maxComp q12 q2 _ q1196) :); have q1210 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q12 q41 39 q37 55 rfl rfl) q1209 :); have q1211 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 39))) q1210 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 42))) (@Tropic.Lin.ofGood q12 q41 _ q4 _ _ _ q350 q351) :); have q1214 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q388 _ q1208) _
     (Tropic.Lin.plus _ _ _ _ _ q1211 _ q1213) :); (Tropic.Lin.finish q12 q41 true q4 true (Tropic.Pack.spot (Nat.pow 55 2)) (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 12)) (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 37)) (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 39)) (Tropic.Pack.spot
     (Nat.pow 55 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 38)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 38)) (Tropic.Pack.spot (Nat.pow 55 40))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 41)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 42)) (Tropic.Pack.spot (Nat.pow 55 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 43)) (Tropic.Pack.spot (Nat.pow 55 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 40))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 34))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 42)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 43)))))) q1214 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q911 :) :); have q1218 := (fun (q1195 : Tropic.Cmp q12 q53 q4 q36) =>
     Tropic.Step.cmp_link _ _ _ _ q1195 (Tropic.Step.cmp_link _ _ _ _ q495 q125) (Classical.byContradiction q1216) :); have q1219 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 35 q36 55 rfl rfl) q1218 :);
     have q1220 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 35))) q1219 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 42))) (@Tropic.Lin.ofGood q12 q41 _ q4 _ _ _ q350 q351) :); have q1223 := (fun
     (q1184 : ¬Tropic.Promo q12 true q4 q5) => have q1185 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q1184 :); have q1194 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 34))) q1185 (Tropic.Pack.spot (Nat.pow 55 12)) q1193 :); have q1221 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q99 _ q1194) _ (Tropic.Lin.plus _ _ _ _ _ q1220 _ q1213) :);
     (Tropic.Lin.finish q12 q41 true q4 true (Tropic.Pack.spot (Nat.pow 55 2)) (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 12)) (Tropic.Pack.spot (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 35)) (Tropic.Pack.spot
     (Nat.pow 55 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 38))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 38)) (Tropic.Pack.spot (Nat.pow 55 40))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 41)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 42)) (Tropic.Pack.spot (Nat.pow 55 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 43)) (Tropic.Pack.spot (Nat.pow 55 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 40))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 34))) (Tropic.Pack.spot
     (Nat.pow 55 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 42)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 19)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 43)))))) q1221 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q911 :) :); have q1224 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1223) :);
     have q1225 := (Tropic.Step.cmp_link _ q53 _ _ q1224 (Tropic.Step.cmp_link _ _ _ _ q495 q125) :); have q1226 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) _ _
     (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q1183 q1225 _ (@Tropic.Mag.plus q12 q41 q53 _ (@Tropic.Mag.weak q12 q41 q53 q53 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q5 _ (Tropic.spot_intro q12 q41 34 q5 55 rfl rfl) q1224
     (Tropic.Step.cmp_link _ _ _ _ q495 q125) (Tropic.Mag.rootMark q12 q53)) _ q707) (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q1226 :) :); have q1228 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 19 q27 55 rfl rfl) (Classical.byContradiction q1227) (Tropic.Step.cmp_link _ _ _ _ q495 q125) (Tropic.Mag.twoMark q12 q225) :);
     have q1229 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q225 _ (@Tropic.Mag.weak q12 q41 q225 q53 q27 _ (Tropic.spot_intro q12 q41 19 q27 55 rfl rfl) _ _ (@Tropic.spot_intro q12 q41 24 _ 55 rfl rfl)
     (Tropic.Step.cost_lb q12 q27) (Tropic.Step.cmp_z _ _ _ _ q134) (Tropic.Mag.twoMark q12 q225)) _ q1086) _ (Tropic.Mag.plus _ _ _ _ q759 _ q1228) :); have q1230 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) q1084 _ (Tropic.Mag.plus _ _ _ _ q234 _ q1229) (@Tropic.checked q12 q41 _ 55 rfl rfl) :); have q1232 := (fun
     (q1083 : Tropic.Cmp q12 q53 q4 q16) => have q1087 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1085 _ q1086) _ (@Tropic.Mag.plus q12 q41 q225 _ (@Tropic.Mag.weak q12 q41 q225 q53 q4 _
     (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q16 _ (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) q1083 (Tropic.Step.cmp_link _ _ _ _ q495 q125) (Tropic.Mag.twoMark q12 q225)) _ q759) :); have q1088 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) _ _ q54 q114 q58 _ (Tropic.Mag.plus _ _ _ _ q207 _ q1087) (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q1088 q1230) :) :);
     have q1233 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 4 q16 55 rfl rfl) q1232 :); have q1234 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1))) q1082 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 4))) q1233 :); have q1243 := (fun (q504 : ¬Tropic.Cmp q12 q53 q4 q35) => have q1237 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q504 :);
     have q1239 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) q1237 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16))) q1238 :); have q1240 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 12))) q1207 _ q1239 :); have q1241 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q506 _ q1234) _ (Tropic.Lin.plus _ _ _ _ _ q1236 _ q1240) :); (Tropic.Lin.finish q12 q41 true q4 true
     (Tropic.Pack.spot (Nat.pow 55 2)) (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot
     (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14))
     (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot (Nat.pow 55 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 10))))))) (Tropic.Pack.spot (Nat.pow 55 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))) (Tropic.Pack.spot (Nat.pow 55 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16))))))) q1241 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q911 :) :); have q1244 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1243)
     (Tropic.Step.cmp_link _ _ _ _ q495 q125) :); have q1245 := (Tropic.Step.of_zero _ q24 true (Tropic.Op.maxComp q12 q13 q22 q1244) :); have q1246 := (Tropic.Lin.ofGood _ _ _ q35 _ _ _
     (Tropic.spot_intro q12 q41 13 q24 55 rfl rfl) q1245 :); have q1251 := (fun (q1248 : Tropic.Good q12 true true q35) => have q1249 := (Tropic.Step.sign_zero _ q35 (Tropic.Op.maxX q12 q13 q22) q1248 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q1243) (Tropic.Step.cmp_link _ _ _ _ q495 q125) q1249 :) :); have q1253 := (fun (q501 : ¬Tropic.Promo q12 false q35 q13) => have q502 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q501 :); have q503 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 12)) q502 2 :); have q1247 := (Tropic.Lin.plus _ _ _ _ _ q503 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 13))) q1246 :); (Tropic.Lin.finish q12 q41 true q35 true (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 11)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 13)) (Tropic.Pack.spot (Nat.pow 55 11)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 12)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 13))))) (Tropic.Lin.plus _ _ _ _ _ q212 _ q1247) 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q1251 :) :); have q1254 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q1253) :); (Tropic.Step.promo_sign _ _ _ _ q500
     (Tropic.Step.sign_cover _ _ q1254) :) :); have q1257 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q1256 :); have q1258 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 9)) q438
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12))) q1257 :); have q1266 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1))) q1082 2 :); have q1271 := (fun (q1264 : ¬Tropic.Cmp q12 q53 q4 q34) =>
     have q1267 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 32 q34 55 rfl rfl) q1264 :); have q1268 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 32))) q1267 (Tropic.Pack.spot
     (Nat.pow 55 9)) q1235 :); have q1269 := (Tropic.Lin.plus _ _ _ _ _ q1265 _ (Tropic.Lin.plus _ _ _ _ _ q1266 _ q1268) :); (Tropic.Lin.finish q12 q41 true q4 true (Tropic.Pack.spot (Nat.pow 55 2))
     (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6))
     (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))))) (Tropic.Pack.spot (Nat.pow 55 8))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 1))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 32))) (Tropic.Pack.spot (Nat.pow 55 9))))) q1269 1 (@Tropic.checked q12 q41 _ 55 rfl rfl) q911 :) :);
     have q1272 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1271) (Tropic.Step.cmp_link _ _ _ _ q495 q125) :); have q1273 := (Tropic.Step.of_zero _ q21 true (Tropic.Op.maxComp q12 q18 q19 q1272) :);
     have q1274 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q12 q41 9 q21 55 rfl rfl) q1273 :); have q1275 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 32)) q460 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 9))) q1274 :); have q1278 := (fun (q1263 : ¬Tropic.Good q12 true false q8) => Tropic.Lin.finish q12 q41 true q8 false (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) 2)
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1)))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 10))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 9)))))
     (Tropic.Lin.plus _ _ _ _ _ q1276 _ q1275) 1 (@Tropic.checked q12 q41 _ 55 rfl rfl) q1263 :); have q1281 := (fun (q1262 : Tropic.Good q12 true true q8) => have q1279 := (Tropic.Step.sign_zero _ _
     (Classical.byContradiction q1278) q1262 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q60) q58 (Tropic.Step.prod_right q12 q7 q8 q9 rfl q1279) :) :); have q1283 := (fun (q499 : ¬Tropic.Cmp q12 q53 q8 q35) =>
     have q1259 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q499 :); have q1260 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) q1259 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 16))) q483 :); have q1261 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q447 _ q436) _ (Tropic.Lin.plus _ _ _ _ _ q1258 _ q1260) :); (Tropic.Lin.finish q12 q41 true q8 true (Tropic.Pack.spot
     (Nat.pow 55 0)) (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33))
     (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot (Nat.pow 55 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))))) (Tropic.Pack.spot
     (Nat.pow 55 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16)))))) q1261 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q1281 :) :);
     have q1284 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1283) q121 :); have q1285 := (Tropic.Step.of_zero _ q24 true (Tropic.Op.maxComp q12 q13 q22 q1284) :); have q1286 := (Tropic.Lin.ofGood _ _ _ q35 _ _ _
     (Tropic.spot_intro q12 q41 13 q24 55 rfl rfl) q1285 :); have q1291 := (fun (q1288 : Tropic.Good q12 true true q35) => have q1289 := (Tropic.Step.sign_zero _ q35 (Tropic.Op.maxX q12 q13 q22) q1288 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q1283) q121 q1289 :) :); have q1293 := (fun (q496 : ¬Tropic.Promo q12 false q35 q13) => have q497 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q496 :);
     have q498 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 12)) q497 2 :); have q1287 := (Tropic.Lin.plus _ _ _ _ _ q498 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))) q1286 :); (Tropic.Lin.finish q12 q41 true q35 true
     (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 11))
     (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 13)) (Tropic.Pack.spot (Nat.pow 55 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 12)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))))) (Tropic.Lin.plus _ _ _ _ _ q212 _ q1287) 0
     (@Tropic.checked q12 q41 _ 55 rfl rfl) q1291 :) :); have q1294 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1293) :); have q1295 := (Tropic.Mag.strong _ _ q28 _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _
     (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) (Tropic.Step.cmp_link _ q53 _ _ q1294 q1284) :); have q1296 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.ofUnit q12 q41 q28 _
     (Tropic.Mag.negUnit _ _ _ q65)) _ (@Tropic.Mag.ofUnit q12 q41 q28 _ q62)) _ (Tropic.Mag.plus _ _ _ _ q196 _ q1295) :); have q1300 := (Tropic.Lin.ofGood _ _ _ q34 _ _ _ (Tropic.spot_intro q12 q41 9 q21 55 rfl rfl) q1273 :);
     have q1305 := (fun (q1302 : Tropic.Good q12 true true q34) => have q1303 := (Tropic.Step.sign_zero _ q34 (Tropic.Op.maxX q12 q18 q19) q1302 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1271)
     (Tropic.Step.cmp_link _ _ _ _ q495 q125) q1303 :) :); have q1307 := (fun (q1297 : ¬Tropic.Cmp q12 q53 q34 q8) => have q1298 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q1297 :);
     have q1299 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 0))) q1298 2 :); have q1301 := (Tropic.Lin.plus _ _ _ _ _ q1299 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 9))) q1300 :);
     (Tropic.Lin.finish q12 q41 true q34 true (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.spot_intro q12 q41 32 q34 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6))
     (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1)))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 0))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 9))))) (Tropic.Lin.plus _ _ _ _ _ q176 _ q1301) 0
     (@Tropic.checked q12 q41 _ 55 rfl rfl) q1305 :) :); have q1308 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 32 q34 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Classical.byContradiction q1307) q1272
     (Tropic.Mag.twoMark q12 q28) :); have q1309 := (Tropic.Mag.plus _ _ _ _ q1308 _ (@Tropic.Mag.times q12 q41 q28 _ (@Tropic.Mag.weak q12 q41 q28 q53 q8 _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q35 _
     (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) (Classical.byContradiction q1283) q121 (Tropic.Mag.twoMark q12 q28)) 2) :); have q1310 := (Tropic.Mag.plus _ _ _ _ q1309 _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.times q12 q41 q28 _
     (@Tropic.Mag.weak q12 q41 q28 q53 q35 _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q13 _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q1294 q1284 (Tropic.Mag.twoMark q12 q28)) 2) _ (@Tropic.Mag.plus q12 q41 q28 _
     (@Tropic.Mag.weak q12 q41 q28 q53 q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q34 _ (Tropic.spot_intro q12 q41 32 q34 55 rfl rfl) (Classical.byContradiction q1271) (Tropic.Step.cmp_link _ _ _ _ q495 q125)
     (Tropic.Mag.twoMark q12 q28)) _ (@Tropic.Mag.weak q12 q41 q28 q53 q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q4 _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q495 q125 (Tropic.Mag.twoMark q12 q28)))) :);
     have q1311 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) (Tropic.Step.cmp_link _ q53 _ _ q1294 q1284) _
     (Tropic.Mag.plus _ _ _ _ q1296 _ q1310) (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q1311 :) :); have q1313 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q1312 :);
     have q1318 := (fun (q494 : ¬Tropic.Cmp q12 q53 q7 q6) => have q1314 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) q494 :); have q1315 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 55 2)) q1313 (Tropic.Pack.spot (Nat.pow 55 1)) q1314 :); have q1316 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q41 _ q7 _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q4 _
     (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q6 _ (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) rfl))) _ q1315 :); (Tropic.Lin.finish q12 q41 false q7 false (Tropic.Pack.spot
     (Nat.pow 55 22)) (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 2)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 22))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 2)) (Tropic.Pack.spot (Nat.pow 55 1)))) q1316 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q125 :) :); have q1321 := (fun
     (q493 : Tropic.Good q12 true true q6) => have q1319 := (Tropic.Step.sign_zero q12 q6 (@And.left _ _ (@Normal.htail_bounds q5 a)) q493 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1318) q125 q1319 :) :);
     have q1323 := (fun (q488 : ¬Tropic.Promo q12 true q6 q7) => have q490 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) q488 :); have q491 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 55 2)) q489 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 22))) q490 :); have q492 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q41 _ q6 _ (@Tropic.Lin.rzNeg q12 q41 _ (@Tropic.Lin.radd q12 q41 q4 _
     (Tropic.spot_intro q12 q41 2 q4 55 rfl rfl) q6 _ (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) q7 _ (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) rfl))) _ q491 :); (Tropic.Lin.finish q12 q41 true q6 true (Tropic.Pack.spot (Nat.pow 55 1))
     (Tropic.spot_intro q12 q41 1 q6 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 2)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 22))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 22))))) q492 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q1321 :) :); have q1325 := (fun
     (q487 : ¬Tropic.Good q12 true false q7) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q1323) (Tropic.Step.sign_cover _ _ q487) :); have q1377 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 2)) q1313 4 :);
     have q1412 := (fun (q455 : ¬Tropic.Good q12 false false q21) => have q1330 := (fun (q1329 : ¬Tropic.Good q12 false false q34) => q455 (Tropic.Op.maxComp q12 q18 q19 q1329) :); have q1332 := (fun (q1328 : Tropic.Cmp q12 q53 q8 q34) =>
     Tropic.Step.cmp_link _ _ _ _ q1328 q121 (Classical.byContradiction q1330) :); have q1333 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 32 q34 55 rfl rfl) q1332 :); have q1334 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 32))) q1333 (Tropic.Pack.spot (Nat.pow 55 9)) q438 :); have q1336 := (fun (q1327 : ¬Tropic.Good q12 true true q8) => Tropic.Lin.finish q12 q41 true q8 true (Tropic.Pack.spot
     (Nat.pow 55 0)) (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot
     (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1))))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10)))))))) (Tropic.Pack.spot (Nat.pow 55 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 32))) (Tropic.Pack.spot (Nat.pow 55 9)))) (Tropic.Lin.plus _ _ _ _ _ q585 _ q1334) 1 (@Tropic.checked q12 q41 _ 55 rfl rfl) q1327 :); have q1337 := (Tropic.Step.prod_sign q12 q7 q8 q9 rfl false true
     (Classical.byContradiction q1325) (Classical.byContradiction q1336) :); have q1339 := (fun (q486 : Tropic.Good q12 true false q8) => have q1326 := (Tropic.Step.prod_sign q12 q7 q8 q9 rfl false false
     (Classical.byContradiction q1325) q486 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q60) q58 (Tropic.Step.sign_zero _ _ q1326 q1337) :) :); have q1362 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q1330) :); have q1363 := (Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q12 q41 32 q34 55 rfl rfl) q1362 :); have q1369 := (fun (q1367 : Tropic.Good q12 true true q21) =>
     Tropic.Lin.finish q12 q41 true q8 false (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6))
     (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1)))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 9))))) (@Tropic.Lin.plus q12 q41 _ q8 _ q1276 _ (@Tropic.Lin.plus q12 q41 _ q8 _ q460 _
     (@Tropic.Lin.ofGood q12 q41 _ q8 _ q21 _ (Tropic.spot_intro q12 q41 9 q21 55 rfl rfl) q1367))) 1 (@Tropic.checked q12 q41 _ 55 rfl rfl) q1339 :); have q1371 := (fun (q1359 : ¬Tropic.Cmp q12 q53 q21 q8) =>
     have q1360 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q1359 :); have q1361 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 0)) q1360 2 :);
     have q1364 := (Tropic.Lin.plus _ _ _ _ _ q1361 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 32))) q1363 :); (Tropic.Lin.finish q12 q41 true q21 true (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.spot_intro q12 q41 9 q21 55 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 2))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 1))))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9))
     (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10)))))))) (Tropic.Pack.spot (Nat.pow 55 8))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 0)) 2) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 32))))) (Tropic.Lin.plus _ _ _ _ _ q1366 _ q1364) 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q1369 :) :); have q1372 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 9 q21 55 rfl rfl) _ _
     (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Classical.byContradiction q1371) q455 (Tropic.Mag.twoMark q12 q28) :); have q1380 := (fun (q1378 : Tropic.Cmp q12 q53 q7 q34) => Tropic.Step.cmp_link _ _ _ _ q1378 q125
     (Classical.byContradiction q1330) :); have q1381 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q41 32 q34 55 rfl rfl) q1380 :); have q1386 := (fun (q1373 : ¬Tropic.Cmp q12 q53 q7 q21) =>
     have q1382 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q41 9 q21 55 rfl rfl) q1373 :); have q1383 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 32))) q1381 (Tropic.Pack.spot
     (Nat.pow 55 9)) q1382 :); have q1384 := (Tropic.Lin.plus _ _ _ _ _ q1376 _ (Tropic.Lin.plus _ _ _ _ _ q1377 _ q1383) :); (Tropic.Lin.finish q12 q41 false q7 false (Tropic.Pack.spot (Nat.pow 55 22))
     (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 2))
     (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 22))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1))))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10)))))))) (Tropic.Pack.spot (Nat.pow 55 8))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 55 2)) 4) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 32))) (Tropic.Pack.spot (Nat.pow 55 9))))) q1384 1 (@Tropic.checked q12 q41 _ 55 rfl rfl) q125 :) :); have q1387 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 9 q21 55 rfl rfl) (Classical.byContradiction q1386) q125 (Tropic.Mag.twoMark q12 q28) :); have q1390 := (fun (q471 : Tropic.Promo q12 false q8 q13) =>
     have q472 := (Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.promo_cmp _ _ _ _ q471) q121 :); have q473 := (Tropic.Mag.strong _ _ q28 _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) s) q472 :); have q474 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.ofUnit q12 q41 q28 _ (Tropic.Mag.negUnit _ _ _ q65)) _ (@Tropic.Mag.ofUnit q12 q41 q28 _ q62)) _
     (Tropic.Mag.plus _ _ _ _ q196 _ q473) :); have q477 := (Tropic.Step.sign_cover _ _ (Tropic.Step.promo_sign _ _ _ _ q471) :); have q478 := (fun (q476 : Tropic.Promo q12 true q8 q13) => Tropic.Step.promo_sign _ _ _ _ q476 q477 :);
     have q479 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q478 :); have q480 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 32)) q460 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 12))) q479 :); have q1341 := (fun (q475 : ¬Tropic.Cmp q12 q53 q8 q35) => have q481 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q475 :); have q484 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) q481 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16))) q483 :); have q485 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q459 _ q436) _
     (Tropic.Lin.plus _ _ _ _ _ q480 _ q484) :); (Tropic.Lin.finish q12 q41 true q8 false (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot
     (Nat.pow 55 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 16)))))) q485 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q1339 :) :); have q1342 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl)
     (Classical.byContradiction q1341) q121 (Tropic.Mag.twoMark q12 q28) :); have q1346 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1341) q121 :); have q1347 := (Tropic.Step.of_zero _ q24 true
     (Tropic.Op.maxComp q12 q13 q22 q1346) :); have q1348 := (Tropic.Lin.ofGood _ _ _ q35 _ _ _ (Tropic.spot_intro q12 q41 13 q24 55 rfl rfl) q1347 :); have q1353 := (fun (q1350 : Tropic.Good q12 true true q35) =>
     have q1351 := (Tropic.Step.sign_zero _ q35 (Tropic.Op.maxX q12 q13 q22) q1350 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1341) q121 q1351 :) :); have q1355 := (fun (q1343 : ¬Tropic.Promo q12 false q35 q13) =>
     have q1344 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q1343 :); have q1345 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 12)) q1344 2 :);
     have q1349 := (Tropic.Lin.plus _ _ _ _ _ q1345 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))) q1348 :); (Tropic.Lin.finish q12 q41 true q35 true (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 11)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 13)) (Tropic.Pack.spot (Nat.pow 55 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 55 12)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))))) (Tropic.Lin.plus _ _ _ _ _ q212 _ q1349) 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q1353 :) :); have q1356 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q1355) :); have q1357 := (Tropic.Mag.weak _ _ _ q53 _ _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q1356 q1346 (Tropic.Mag.twoMark q12 q28) :);
     have q1358 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q1342 2) _ (Tropic.Mag.times _ _ _ _ q1357 2) :); have q1388 := (Tropic.Mag.plus _ _ _ _ q1358 _ (Tropic.Mag.plus _ _ _ _ q1372 _ q1387) :);
     have q1389 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) q472 _ (Tropic.Mag.plus _ _ _ _ q474 _ q1388)
     (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q1389 :) :); have q1391 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q1390 :); have q1392 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 55 32)) q460 (Tropic.Pack.spot (Nat.pow 55 12)) q1391 :); have q1397 := (fun (q464 : ¬Tropic.Cmp q12 q53 q8 q24) => have q1393 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q12 q41 13 q24 55 rfl rfl) q464 :); have q1394 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))) q1393 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16))) q483 :);
     have q1395 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q470 _ q436) _ (Tropic.Lin.plus _ _ _ _ _ q1392 _ q1394) :); (Tropic.Lin.finish q12 q41 true q8 false (Tropic.Pack.spot (Nat.pow 55 0))
     (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0))
     (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 11)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 13)) (Tropic.Pack.spot (Nat.pow 55 11)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot (Nat.pow 55 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 12)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16)))))) q1395 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q1339 :) :); have q1399 := (fun
     (q463 : ¬Tropic.Good q12 false false q35) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1397) q121 (Tropic.Op.maxComp q12 q13 q22 q463) :); have q1400 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q1399) :);
     have q1401 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q1400 :); have q1402 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) q1401 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 16))) q483 :); have q1405 := (fun (q456 : ¬Tropic.Cmp q12 q53 q8 q13) => have q461 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q456 :);
     have q462 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 32)) q460 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12))) q461 :); have q1403 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q459 _ q436) _
     (Tropic.Lin.plus _ _ _ _ _ q462 _ q1402) :); (Tropic.Lin.finish q12 q41 true q8 false (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot
     (Nat.pow 55 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 16)))))) q1403 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q1339 :) :); have q1406 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1405) q121 :); have q1407 := (Tropic.Mag.strong _ _ q28 _ _ _
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) q1406 :); have q1408 := (Tropic.Mag.plus _ _ _ _ q1407 _ (@Tropic.Mag.times q12 q41 q28 _
     (@Tropic.Mag.weak q12 q41 q28 q53 q8 _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q13 _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) (Classical.byContradiction q1405) q121 (Tropic.Mag.twoMark q12 q28)) 2) :);
     have q1409 := (Tropic.Mag.plus _ _ _ _ q1408 _ (Tropic.Mag.plus _ _ _ _ q1372 _ q1387) :); have q1410 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.ofUnit q12 q41 q28 _
     (Tropic.Mag.negUnit _ _ _ q65)) _ q197) _ q1409 :); have q1411 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) s) q1406 _ q1410 (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q1411 :) :); have q1413 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q1412) :);
     have q1414 := (Tropic.Lin.ofGood _ _ _ q34 _ _ _ (Tropic.spot_intro q12 q41 9 q21 55 rfl rfl) q1413 :); have q1421 := (fun (q1419 : ¬Tropic.Good q12 true false q8) => Tropic.Lin.finish q12 q41 true q8 false (Tropic.Pack.spot
     (Nat.pow 55 0)) (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0))
     (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 1)))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 9))))) (@Tropic.Lin.plus q12 q41 _ q8 _ q1276 _ (@Tropic.Lin.plus q12 q41 _ q8 _ q460 _ (@Tropic.Lin.ofGood q12 q41 _ q8 _ q21 _ (Tropic.spot_intro q12 q41 9 q21 55 rfl rfl) q1413))) 1
     (@Tropic.checked q12 q41 _ 55 rfl rfl) q1419 :); have q1422 := (Tropic.Step.prod_sign q12 q7 q8 q9 rfl false false (Classical.byContradiction q1325) (Classical.byContradiction q1421) :); have q1425 := (fun
     (q1418 : Tropic.Good q12 true true q8) => have q1423 := (Tropic.Step.prod_sign q12 q7 q8 q9 rfl false true (Classical.byContradiction q1325) q1418 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q60) q58
     (Tropic.Step.sign_zero _ _ q1422 q1423) :) :); have q1430 := (fun (q1417 : ¬Tropic.Cmp q12 q53 q8 q34) => have q1426 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 32 q34 55 rfl rfl) q1417 :);
     have q1427 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 32))) q1426 (Tropic.Pack.spot (Nat.pow 55 9)) q438 :); (Tropic.Lin.finish q12 q41 true q8 true (Tropic.Pack.spot (Nat.pow 55 0))
     (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0))
     (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1))))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10)))))))) (Tropic.Pack.spot (Nat.pow 55 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 32)))
     (Tropic.Pack.spot (Nat.pow 55 9)))) (Tropic.Lin.plus _ _ _ _ _ q585 _ q1427) 1 q1428 q1425 :) :); have q1433 := (fun (q1416 : Tropic.Good q12 true true q34) => have q1431 := (Tropic.Step.sign_zero _ q34
     (Tropic.Op.maxX q12 q18 q19) q1416 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1430) q121 q1431 :) :); have q1435 := (fun (q452 : ¬Tropic.Cmp q12 q53 q34 q8) => have q453 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q452 :); have q454 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 0))) q453 2 :); have q1415 := (Tropic.Lin.plus _ _ _ _ _ q454 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 9))) q1414 :); (Tropic.Lin.finish q12 q41 true q34 true (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.spot_intro q12 q41 32 q34 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) 2) (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1)))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot
     (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10)))))))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 0))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 9)))))
     (Tropic.Lin.plus _ _ _ _ _ q176 _ q1415) 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q1433 :) :); have q1436 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1430) q121 :); have q1437 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 32 q34 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Classical.byContradiction q1435) q1436 (Tropic.Mag.twoMark q12 q28) :); have q1442 := (fun (q1440 : Tropic.Cmp q12 q53 q7 q21) =>
     Tropic.Step.cmp_link _ _ _ _ q1440 q125 (Classical.byContradiction q1412) :); have q1443 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q41 9 q21 55 rfl rfl) q1442 :); have q1447 := (fun
     (q1438 : ¬Tropic.Cmp q12 q53 q7 q34) => have q1439 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q41 32 q34 55 rfl rfl) q1438 :); have q1444 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 32))) q1439 (Tropic.Pack.spot (Nat.pow 55 9)) q1443 :); have q1445 := (Tropic.Lin.plus _ _ _ _ _ q1376 _ (Tropic.Lin.plus _ _ _ _ _ q1377 _ q1444) :); (Tropic.Lin.finish q12 q41 false q7 false (Tropic.Pack.spot
     (Nat.pow 55 22)) (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 2)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 22))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot
     (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1))))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10)))))))) (Tropic.Pack.spot (Nat.pow 55 8))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 55 2)) 4) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 32))) (Tropic.Pack.spot (Nat.pow 55 9))))) q1445 1 (@Tropic.checked q12 q41 _ 55 rfl rfl) q125 :) :); have q1448 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 22 q7 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 32 q34 55 rfl rfl) (Classical.byContradiction q1447) q125 (Tropic.Mag.twoMark q12 q28) :); have q1452 := (fun (q448 : Tropic.Promo q12 true q8 q13) =>
     have q449 := (Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.promo_cmp _ _ _ _ q448) q121 :); have q450 := (Tropic.Mag.strong _ _ q28 _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) s) q449 :); have q451 := (Tropic.Mag.plus _ _ _ _ q450 _ (@Tropic.Mag.times q12 q41 q28 _ (@Tropic.Mag.weak q12 q41 q28 q53 q8 _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q13 _
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q448) q121 (Tropic.Mag.twoMark q12 q28)) 2) :); have q1449 := (Tropic.Mag.plus _ _ _ _ q451 _ (Tropic.Mag.plus _ _ _ _ q1437 _ q1448) :);
     have q1450 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.ofUnit q12 q41 q28 _ (Tropic.Mag.negUnit _ _ _ q65)) _ q197) _ q1449 :); have q1451 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) q449 _ q1450 (@Tropic.checked q12 q41 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q1451 :) :);
     have q1453 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q1452 :); have q1454 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 9)) q438 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 12))) q1453 :); have q1459 := (fun (q442 : ¬Tropic.Cmp q12 q53 q8 q35) => have q1455 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 33 q35 55 rfl rfl) q442 :); have q1456 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) q1455 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16))) q483 :); have q1457 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q447 _ q436) _
     (Tropic.Lin.plus _ _ _ _ _ q1454 _ q1456) :); (Tropic.Lin.finish q12 q41 true q8 true (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot
     (Nat.pow 55 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))))) (Tropic.Pack.spot (Nat.pow 55 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 33))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 16)))))) q1457 0 (@Tropic.checked q12 q41 _ 55 rfl rfl) q1425 :) :); have q1460 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1459) q121 :); have q1462 := (fun
     (q441 : Tropic.Cmp q12 q53 q8 q24) => Tropic.Step.cmp_link _ _ _ _ q441 q121 (Tropic.Op.maxComp q12 q13 q22 q1460) :); have q1463 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q41 13 q24 55 rfl rfl) q1462 :);
     have q1464 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))) q1463 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16))) q483 :); have q1467 := (fun (q10 : ¬Tropic.Promo q12 false q8 q13) =>
     have q439 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q10 :); have q440 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 9)) q438 (Tropic.Pack.spot (Nat.pow 55 12)) q439 :);
     have q1465 := (Tropic.Lin.plus _ _ _ _ _ q437 _ (Tropic.Lin.plus _ _ _ _ _ q440 _ q1464) :); (Tropic.Lin.finish q12 q41 true q8 true (Tropic.Pack.spot (Nat.pow 55 0)) (@Tropic.spot_intro q12 _ 0 q8 55 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot
     (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 11)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 13)) (Tropic.Pack.spot (Nat.pow 55 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot
     (Nat.pow 55 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16)))))) q1465 0
     (@Tropic.checked q12 q41 _ 55 rfl rfl) q1425 :) :); have q1468 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1467) :); have q1469 := (Tropic.Mag.strong _ _ q28 _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _
     (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) (Tropic.Step.cmp_link _ q53 _ _ q1468 q121) :); have q1470 := (Tropic.Mag.plus _ _ _ _ q1469 _ (@Tropic.Mag.times q12 q41 q28 _
     (@Tropic.Mag.weak q12 q41 q28 q53 q8 _ (Tropic.spot_intro q12 q41 0 q8 55 rfl rfl) q13 _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) q1468 q121 (Tropic.Mag.twoMark q12 q28)) 2) :); have q1471 := (Tropic.Mag.plus _ _ _ _ q1470 _
     (Tropic.Mag.plus _ _ _ _ q1437 _ q1448) :); have q1472 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q41 q28 _ (@Tropic.Mag.ofUnit q12 q41 q28 _ (Tropic.Mag.negUnit _ _ _ q65)) _ q197) _ q1471 :);
     have q1475 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q41 12 q13 55 rfl rfl) _ _ (Tropic.spot_intro q12 q41 17 q26 55 rfl rfl) q1473 (Tropic.Step.cmp_link _ q53 _ _ q1468 q121) _ q1472 q1474 :);
     (Tropic.Mag.finish _ _ q1475 :)
   exact Classical.byContradiction q1476)

set_option maxHeartbeats 4000000 in
theorem Plays.law (h : Plays X) (lx : Legal X) (box : ∀ v l, (X v l).box certRadius)
    (pos : 0 < V.dim)
    {v w : Temp p.I} {a}
    (mv : ∀ i, precision.Mod (v i))
    (mw : ∀ i, precision.Mod (w i))
    (ma : precision.Mod a) :
    ((ravg fun l =>
      (X (round v) l).tail (X (round w) l) (G.res a) ^ 2) / V.dim).val =ₐ[precision.v]
      Normal.htail (sigma v w) a ^ 2 := by
  have m : |G.res a - sound G (find a)| ≤ G.res step := by
    unfold sound; (set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1
                   let q2 := note (find a)
                   let q3 := Scale.res G q2
                   let q4 := Scale.res G a - q3
                   let q5 := |q4|
                   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                   let q9 := Q 502900000
                   let q10 := Tropic.Step.zero q8
                   have q12 := fun (q6 : Tropic.Good q8 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q8 true true q9) (Tropic.Op.ltNot q8 q10 q9) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q9 true q6)
                   let q13 := Tropic.Step.one q8
                   have q14 := Tropic.Step.cmp_link q8 (Scale.v precision) q9 q13 (@And.right _ _ (@QS_cmp _)) q12
                   let q15 := Q 502950000
                   let q16 := (Q 508500000)⁻¹
                   let q17 := Tropic.Step.cost q8 (Q 508500000)
                   let q18 := Slack 600000000
                   let q19 := q2 - Scale.R.val q3
                   let q20 := |Scale.R.val q4|
                   let q21 := Scale.R.val (Scale.res G step)
                   let q22 := Tropic.Op.sub q8 q20 q21
                   let q23 := Scale.R.val (Scale.res G a) - Scale.R.val q3
                   let q24 := a - Scale.R.val (Scale.res G a)
                   let q25 := Tropic.Op.neg q8 q23
                   let q26 := Tropic.Step.cost q8 (Scale.v precision)
                   have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                   let q28 : (Tropic.Basis q8) := { base := 41, env := Tropic.fork q8 16 (Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q13) fun h => Q 508500000) (Tropic.fork q8 2 (fun h => q16) fun h =>
                                                      q15)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q2) fun h => q17) (Tropic.fork q8 6 (fun h => Q 509999999) fun h => Tropic.Step.cost q8 (Q 509999999)))) (Tropic.fork q8 11
                                                      (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h => q18) fun h => Tropic.Step.cost q8 q15) (Tropic.fork q8 10 (fun h => q19) fun h => q22)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => q23)
                                                      fun h => Scale.R.val q3) (Tropic.fork q8 14 (fun h => Scale.R.val (Scale.res G a)) (Tropic.fork q8 15 (fun h => Tropic.Op.sub q8 q20 q23) fun h => q20))))) (Tropic.fork q8 25
                     (Tropic.fork q8 20 (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q21) fun h => a - q2) (Tropic.fork q8 19 (fun h => a) fun h => Tropic.Op.sub q8 |a - q2| (a - q2))) (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h =>
                     |a - q2|) fun h => Tropic.Op.sub q8 |a - q2| q16) (Tropic.fork q8 23 (fun h => q24) (Tropic.fork q8 24 (fun h => step - q21) fun h => q25)))) (Tropic.fork q8 29 (Tropic.fork q8 27 (Tropic.fork q8 26 (fun h => q10)
                     fun h => Tropic.Op.sub q8 q20 q25) (Tropic.fork q8 28 (fun h => Tropic.Op.neg q8 (a - q2)) fun h => Tropic.Op.sub q8 |a - q2| (Tropic.Op.neg q8 (a - q2)))) (Tropic.fork q8 31 (Tropic.fork q8 30 (fun h => q26) fun h =>
                     Scale.v precision) (Tropic.fork q8 32 (fun h => q9) (Tropic.fork q8 33 (fun h => 2) fun h => Tropic.Op.sub q8 2 (Scale.v precision)))))) }
                   have q29 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl)
                   have q30 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q29) 2
                   have q31 := Tropic.spot_intro q8 q28 1 (Q 508500000) 41 rfl rfl
                   have q32 := @Nat.le_of_ble_eq_true (Nat.succ 502950000) 508500000 rfl
                   have q33 := @Iff.mp _ (¬Tropic.Cmp q8 q15 (Q 508500000) q13) (@Iff.refl _) (Q_gap q32)
                   have q34 := Tropic.Mag.ofInv _ _ _ _ q31 _ _ (Tropic.spot_intro q8 q28 2 q16 41 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q33)
                   have q35 := Tropic.Mag.ofUnit _ _ q15 _ (Tropic.Mag.negUnit _ _ _ q34)
                   have q36 := @Nat.le_of_ble_eq_true (Nat.succ 502900000) 502950000 rfl
                   have q37 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q15 q13) (@Iff.refl _) (Q_gap q36)
                   have q38 := Tropic.Mag.strong _ _ q15 _ _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) _ _ (Tropic.spot_intro q8 q28 3 q15 41 rfl rfl) q37 q14
                   let q40 := Tropic.Step.two q8
                   have q41 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q15 (Q 508500000)) (Q 509999999)) (Scale.v G))
                   have q42 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q41)
                   have q43 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q8 q28 5 q17 41 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q42)
                   have q44 := Tropic.Mag.plus _ _ _ _ q43 _ (@Tropic.Mag.weak q8 q28 _ q40 _ _ q31 q17 _ (Tropic.spot_intro q8 q28 5 q17 41 rfl rfl) (@Tropic.Step.cost_lb q8 _) (Tropic.Step.cmp_z _ _ _ _ q33) (@Tropic.Mag.twoMark q8 _))
                   have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q28 _ _ q29) _ q44
                   have q46 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) _ _ q31 q33 q14 _ q45 (@Tropic.checked q8 q28 _ 41 rfl rfl)
                   have q47 := Tropic.spot_intro q8 q28 6 (Q 509999999) 41 rfl rfl
                   have q48 := @Nat.le_of_ble_eq_true (Nat.succ 508500000) 509999999 rfl
                   have q49 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 508500000) (Q 509999999) q13) (@Iff.refl _) (Q_gap q48)
                   have q50 := Tropic.spot_intro q8 q28 7 (Tropic.Step.cost q8 (Q 509999999)) 41 rfl rfl
                   have q51 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q15 (Q 508500000)) (Q 509999999)) (Scale.v G))
                   have q52 := Tropic.Mag.weak _ _ _ q40 _ _ q47 _ _ q50 (Tropic.Step.cost_lb q8 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q49) q51
                   have q53 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q28 _ _ _ (@Tropic.spot_intro q8 q28 7 _ 41 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q41))) _ q52
                   have q54 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q28 _ _ q29) _ q53
                   have q55 := Tropic.checked q8 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0))
                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6))))))) 41 rfl rfl
                   have q56 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) _ _ q47 q49 q14 _ q54 q55
                   have q57 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 509999999) q18 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                   have q60 := fun (q58 : Tropic.Good q8 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q8 true true q18) (Tropic.Op.ltNot q8 q10 q18) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q8 q18 true q58)
                   have q61 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 8 q18 41 rfl rfl) _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) (@tall _ qi1) q60 (@Tropic.Mag.rightMark q8 _ _ _ q41)
                   have q62 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) _ _ (Tropic.spot_intro q8 q28 8 q18 41 rfl rfl) q57 q14 _ q61 (@Tropic.checked q8 q28 _ 41 rfl rfl)
                   have q63 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q46 q56) q62
                   have q68 := Tropic.spot_intro q8 q28 13 (Scale.R.val q3) 41 rfl rfl
                   have q69 := Tropic.spot_intro q8 q28 14 (Scale.R.val (Scale.res G a)) 41 rfl rfl
                   have q70 := Tropic.Op.subRow q8 (Scale.R.val (Scale.res G a)) (Scale.R.val q3)
                   have q71 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q28 12 q23 41 rfl rfl) _ _ q68 _ _ q69 q70
                   have q72 := Tropic.Lin.rzPlus _ _ _ q71 _ (@Tropic.Lin.rzNeg q8 q28 _ (@Tropic.Lin.radd q8 q28 q25 _ (@Tropic.spot_intro q8 q28 25 q25 41 rfl rfl) q23 _ (Tropic.spot_intro q8 q28 12 q23 41 rfl rfl) q10 _
                     (@Tropic.spot_intro q8 q28 26 q10 41 rfl rfl) (@Tropic.Op.negRow q8 q23)))
                   have q73 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q28 _ (@Tropic.Lin.radd q8 q28 q22 _ (Tropic.spot_intro q8 q28 11 q22 41 rfl rfl) q21 _ (@Tropic.spot_intro q8 q28 17 q21 41 rfl rfl) q20 _
                     (@Tropic.spot_intro q8 q28 16 q20 41 rfl rfl) (@Tropic.Op.subRow q8 q20 q21))) _ (@Tropic.Lin.rzNeg q8 q28 _ (@Tropic.Lin.radd q8 q28 _ _ (@Tropic.spot_intro q8 q28 18 _ 41 rfl rfl) q2 _
                     (Tropic.spot_intro q8 q28 4 q2 41 rfl rfl) a _ (@Tropic.spot_intro q8 q28 19 a 41 rfl rfl) (@Tropic.Op.subRow q8 a q2)))
                   have q74 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q28 _ _ (@Tropic.spot_intro q8 q28 27 _ 41 rfl rfl) q25 _ (@Tropic.spot_intro q8 q28 25 q25 41 rfl rfl) q20 _ (@Tropic.spot_intro q8 q28 16 q20 41 rfl rfl)
                     (@Tropic.Op.subRow q8 q20 q25)) _ q73
                   have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q28 _ (@Tropic.Lin.radd q8 q28 _ _ (@Tropic.spot_intro q8 q28 29 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q8 q28 28 _ 41 rfl rfl) _ _
                     (@Tropic.spot_intro q8 q28 21 _ 41 rfl rfl) (@Tropic.Op.subRow q8 _ _))) _ (@Tropic.Lin.radd q8 q28 _ _ (@Tropic.spot_intro q8 q28 22 _ 41 rfl rfl) q16 _ (Tropic.spot_intro q8 q28 2 q16 41 rfl rfl) _ _
                     (@Tropic.spot_intro q8 q28 21 _ 41 rfl rfl) (@Tropic.Op.subRow q8 _ q16))
                   have q76 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q28 _ _ (@Tropic.spot_intro q8 q28 28 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q8 q28 18 _ 41 rfl rfl) q10 _ (@Tropic.spot_intro q8 q28 26 q10 41 rfl rfl)
                     (@Tropic.Op.negRow q8 _)) _ q75
                   have q77 := Tropic.Op.subRow q8 a (Scale.R.val (Scale.res G a))
                   have q78 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q28 23 q24 41 rfl rfl) _ _ q69 _ _ (Tropic.spot_intro q8 q28 19 a 41 rfl rfl) q77
                   have q79 := Tropic.spot_intro q8 q28 24 (step - q21) 41 rfl rfl
                   have q80 := Tropic.Lin.radd _ _ _ _ q79 _ _ (Tropic.spot_intro q8 q28 17 q21 41 rfl rfl) _ _ (Tropic.spot_intro q8 q28 2 q16 41 rfl rfl) (Tropic.Op.subRow q8 q16 q21)
                   have q81 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q28 _ (@Tropic.Lin.radd q8 q28 q19 _ (Tropic.spot_intro q8 q28 10 q19 41 rfl rfl) _ _ q68 q2 _ (Tropic.spot_intro q8 q28 4 q2 41 rfl rfl)
                     (@Tropic.Op.subRow q8 q2 _))) _ q80
                   have q82 := Tropic.Lin.rzPlus _ _ _ q76 _ (Tropic.Lin.rzPlus _ _ _ q78 _ q81)
                   have q83 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q72 _ q74) _ q82
                   have q85 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q28 18 (a - q2) 41 rfl rfl) _ _ (Tropic.spot_intro q8 q28 4 q2 41 rfl rfl) _ _ (Tropic.spot_intro q8 q28 19 a 41 rfl rfl) (Tropic.Op.subRow q8 a q2)
                   have q86 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q28 _ (@Tropic.Lin.radd q8 q28 q22 _ (Tropic.spot_intro q8 q28 11 q22 41 rfl rfl) q21 _ (Tropic.spot_intro q8 q28 17 q21 41 rfl rfl) q20 _
                     (@Tropic.spot_intro q8 q28 16 q20 41 rfl rfl) (@Tropic.Op.subRow q8 q20 q21))) _ q85
                   have q87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q8 q28 _ (@Tropic.Lin.rzNeg q8 q28 _ q71) _ (@Tropic.Lin.radd q8 q28 _ _ (@Tropic.spot_intro q8 q28 15 _ 41 rfl rfl) q23 _
                     (Tropic.spot_intro q8 q28 12 q23 41 rfl rfl) q20 _ (@Tropic.spot_intro q8 q28 16 q20 41 rfl rfl) (@Tropic.Op.subRow q8 q20 q23))) _ q86
                   have q88 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q28 _ (@Tropic.Lin.radd q8 q28 _ _ (@Tropic.spot_intro q8 q28 20 _ 41 rfl rfl) _ _ (Tropic.spot_intro q8 q28 18 (a - q2) 41 rfl rfl) _ _
                     (@Tropic.spot_intro q8 q28 21 _ 41 rfl rfl) (@Tropic.Op.subRow q8 _ _))) _ (@Tropic.Lin.radd q8 q28 _ _ (@Tropic.spot_intro q8 q28 22 _ 41 rfl rfl) q16 _ (Tropic.spot_intro q8 q28 2 q16 41 rfl rfl) _ _
                     (@Tropic.spot_intro q8 q28 21 _ 41 rfl rfl) (@Tropic.Op.subRow q8 _ q16))
                   have q89 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q28 _ q78) _ (@Tropic.Lin.rzPlus q8 q28 _ (@Tropic.Lin.radd q8 q28 q19 _ (Tropic.spot_intro q8 q28 10 q19 41 rfl rfl) _ _ q68 q2 _
                     (Tropic.spot_intro q8 q28 4 q2 41 rfl rfl) (@Tropic.Op.subRow q8 q2 _)) _ q80)
                   have q90 := Tropic.Lin.rzPlus _ _ _ q87 _ (Tropic.Lin.rzPlus _ _ _ q88 _ q89)
                   have q91 := Tropic.spot_intro q8 q28 15 (Tropic.Op.sub q8 q20 q23) 41 rfl rfl
                   have q93 := Tropic.Lin.ofGood _ _ true q22 false _ _ (@Tropic.spot_intro q8 q28 20 _ 41 rfl rfl) (@Tropic.Op.maxX q8 _ _)
                   have q98 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q15 (Q 508500000)) (Q 509999999)) (Scale.v G)) q9)
                   have q99 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q98)
                   have q100 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q99)
                   have q101 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q8 q28 5 q17 41 rfl rfl) q100
                   have q102 := Tropic.Mag.plus _ _ _ _ q101 _ (@Tropic.Mag.weak q8 q28 _ q40 _ _ q31 q17 _ (Tropic.spot_intro q8 q28 5 q17 41 rfl rfl) (@Tropic.Step.cost_lb q8 _) (Tropic.Step.cmp_z _ _ _ _ q33) (@Tropic.Mag.twoMark q8 _))
                   have q103 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q28 _ _ q29) _ q102
                   have q104 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) _ _ q31 q33 q14 _ q103 (@Tropic.checked q8 q28 _ 41 rfl rfl)
                   have q105 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q28 _ _ q29) _ (@Tropic.Mag.plus q8 q28 _ _ (@Tropic.Mag.marked q8 q28 _ _ _ q50 (@Tropic.Mag.rightMark q8 _ _ _ q99)) _
                     (@Tropic.Mag.weak q8 q28 _ q40 _ _ q47 _ _ q50 (Tropic.Step.cost_lb q8 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q49) (@Tropic.Mag.twoMark q8 _)))
                   have q106 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) _ _ q47 q49 q14 _ q105 q55
                   have q107 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q104 q106) (@Tropic.Mag.forceOut q8 q28 _ _ q13 _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) q18 _ (Tropic.spot_intro q8 q28 8 q18 41 rfl rfl) q57 q14 _
                     (@Tropic.Mag.weak q8 q28 _ _ q18 _ (Tropic.spot_intro q8 q28 8 q18 41 rfl rfl) q13 _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) (@tall _ qi1) q60 (@Tropic.Mag.rightMark q8 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q98)))
                     (@Tropic.checked q8 q28 _ 41 rfl rfl))
                   have q108 := Tropic.spot_intro q8 q28 31 (Scale.v precision) 41 rfl rfl
                   have q110 := Tropic.Mag.ofUnit _ _ q40 _ (Tropic.Mag.negUnit _ _ _ q29)
                   have q113 := fun (q111 : Tropic.Good q8 false false q26) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q111)
                   have q117 := @Iff.mp _ (¬Tropic.Cmp q8 q40 q9 q13) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                   have q118 := Tropic.checked q8 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 32)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0))
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 32))))) 41 rfl rfl
                   have q120 := fun (q109 : Tropic.Cmp q8 q40 q26 q13) => have q114 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 30 q26 41 rfl rfl) _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) q109 q113
                     (Tropic.Mag.rootMark q8 q40) :); have q115 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q28 30 q26 41 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q110 _ q114) (@Tropic.checked q8 q28 _ 41 rfl rfl) :);
                     have q116 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 32 q9 41 rfl rfl) _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) (@And.right _ _ (@QS_cmp _)) q12 q115 :);
                     have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) _ _ (Tropic.spot_intro q8 q28 32 q9 41 rfl rfl) q117 q14 _ q116 q118 :); (Tropic.Mag.finish _ _ q119 :)
                   have q121 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q15 (Q 508500000)) (Q 509999999)) (Scale.v G)) q9)
                   have q122 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q8 q28 30 q26 41 rfl rfl) _ _ q108 (Tropic.Step.cost_ub _ _ q120) q113 q121
                   have q124 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzPlus q8 q28 _ (@Tropic.Lin.rscale q8 q28 _ _ (@Tropic.spot_intro q8 q28 33 _ 41 rfl rfl) q13 _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) 1 2
                     (@Tropic.Op.castRow q8 2)) _ (@Tropic.Lin.radd q8 q28 _ _ (@Tropic.spot_intro q8 q28 34 _ 41 rfl rfl) _ _ q108 _ _ (@Tropic.spot_intro q8 q28 33 _ 41 rfl rfl) (@Tropic.Op.subRow q8 _ _)))
                   have q125 := Tropic.spot_intro q8 q28 34 (Tropic.Op.sub q8 2 (Scale.v precision)) 41 rfl rfl
                   have q126 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 2 (Scale.v precision))) (Tropic.Op.leSub q8 2 (Scale.v precision)) (Scale.two_le (QS 502900000))
                   have q129 := fun (q123 : ¬Tropic.Promo q8 true q13 (Scale.v precision)) => have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 31))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q108 q123)
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 34))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q125 q126) :);
                     (Tropic.Lin.finish q8 q28 true q13 true (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                        (Nat.pow 41 33)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 34)) (Tropic.Pack.spot (Nat.pow 41 31)))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 33))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 34)))))
                        (Tropic.Lin.plus _ _ _ _ _ q124 _ q127) 1 (@Tropic.checked q8 q28 _ 41 rfl rfl) (Tropic.Step.pos_one q8) :)
                   have q130 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q129)
                   have q131 := Tropic.Mag.weak _ _ _ _ _ _ q108 _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q40 _ _ q130 q14) (@Tropic.Mag.rightMark q8 _ _ q9 q98)
                   have q132 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q28 _ _ (@Tropic.Mag.negUnit q8 q28 _ q29)) _ (Tropic.Mag.plus _ _ _ _ q122 _ q131)
                   have q133 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q28 30 q26 41 rfl rfl) _ q132 (@Tropic.checked q8 q28 _ 41 rfl rfl)
                   have q136 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q28 _ _ q29) _ (@Tropic.Mag.plus q8 q28 _ _ (@Tropic.Mag.marked q8 q28 _ q15 _ (@Tropic.spot_intro q8 q28 9 _ 41 rfl rfl) (@Tropic.Mag.leftMark q8 _ q15 _
                     (Tropic.Mag.leftMark _ _ _ _ q99))) _ (@Tropic.Mag.weak q8 q28 _ q40 q15 _ (Tropic.spot_intro q8 q28 3 q15 41 rfl rfl) _ _ (@Tropic.spot_intro q8 q28 9 _ 41 rfl rfl) (@Tropic.Step.cost_lb q8 q15)
                     (@Tropic.Step.cmp_z q8 q9 q15 q13 q37) q121))
                   have q137 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) _ _ (Tropic.spot_intro q8 q28 3 q15 41 rfl rfl) q37 q14 _ q136 (@Tropic.checked q8 q28 _ 41 rfl rfl)
                   have q139 := fun (q97 : ¬Tropic.Cmp q8 (Scale.v G) a q13) => have q134 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 19 a 41 rfl rfl) _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) ma
                     (Tropic.Step.cmp_z _ _ _ _ q97) q133 :); have q135 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) _ _ (Tropic.spot_intro q8 q28 19 a 41 rfl rfl) q97 q14 _ q134
                     (@Tropic.checked q8 q28 _ 41 rfl rfl) :); have q138 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q107 q135) q137 :); (Tropic.Mag.finish _ _ q138 :)
                   have q140 := Tropic.Op.impApp _ _ (@Scale.res_approx G a) (Classical.byContradiction q139)
                   have q141 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q13 q24) (@Iff.refl _) q140
                   let q143 := Scale.R.val q5
                   have q162 := Tropic.spot_intro q8 q28 22 (Tropic.Op.sub q8 |a - q2| q16) 41 rfl rfl
                   have q163 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 |a - q2| q16)) (Tropic.Op.leSub q8 (|a - q2|) q16) (finds ma)
                   have q170 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q8 q28 5 q17 41 rfl rfl)
                   have q172 := Tropic.Mag.ofUnit _ _ q15 _ (Tropic.Mag.negUnit _ _ _ q29)
                   have q175 := fun (q173 : Tropic.Good q8 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q173)
                   have q179 := Tropic.Mag.weak _ _ _ q40 _ _ q31 _ _ (Tropic.spot_intro q8 q28 5 q17 41 rfl rfl) (Tropic.Step.cost_lb q8 (Q 508500000)) (Tropic.Step.cmp_z _ _ _ _ q33) (Tropic.Mag.twoMark q8 q15)
                   have q180 := Tropic.Mag.ofUnit q8 q28 q15 (Tropic.Pack.spot (Nat.pow 41 0)) q29
                   have q183 := fun (q171 : Tropic.Cmp q8 q40 q17 q13) => have q176 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 5 q17 41 rfl rfl) _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) q171 q175
                     (Tropic.Mag.twoMark q8 q15) :); have q177 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q28 5 q17 41 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q172 _ q176) (@Tropic.checked q8 q28 _ 41 rfl rfl) :);
                     have q178 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q8 q28 5 q17 41 rfl rfl) q177 :); have q181 := (Tropic.Mag.plus _ _ _ _ q178 _ q179 :); have q182 := (Tropic.Mag.forceOut _ _ _ _ _ _
                     (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) _ _ q31 q33 q14 _ (Tropic.Mag.plus _ _ _ _ q180 _ q181) (@Tropic.checked q8 q28 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q182 :)
                   have q184 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q8 q28 5 q17 41 rfl rfl) _ _ q31 (Tropic.Step.cost_ub _ _ q183) q175 (Tropic.Mag.twoMark q8 (Scale.v G))
                   have q185 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q28 _ _ (@Tropic.Mag.ofUnit q8 q28 _ _ q29) _ (@Tropic.Mag.ofUnit q8 q28 _ _ (Tropic.Mag.negUnit _ _ _ q34))) _ (Tropic.Mag.plus _ _ _ _ q170 _ q184)
                   have q187 := fun (q169 : ¬Tropic.Cmp q8 (Scale.v G) q16 q13) => have q186 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) _ _ (Tropic.spot_intro q8 q28 2 q16 41 rfl rfl) q169 q14 _ q185
                     (@Tropic.checked q8 q28 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q186 :)
                   have q188 := Tropic.Op.impApp _ _ (@Scale.res_approx G step) (Classical.byContradiction q187)
                   have q189 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q13 (step - q21)) (@Iff.refl _) q188
                   have q202 := Tropic.Lin.ofGood _ _ true q22 false _ _ (@Tropic.spot_intro q8 q28 29 _ 41 rfl rfl) (@Tropic.Op.maxY q8 _ _)
                   have q231 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q29)
                   have q235 := @Iff.mp _ (¬Tropic.Cmp q8 q40 q15 q13) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                   have q236 := Tropic.checked q8 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 41 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3)))) (Tropic.Pack.plus
                     (Tropic.Pack.spot (Nat.pow 41 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4))))))) 41 rfl rfl
                   have q240 := Tropic.Mag.weak _ _ _ _ _ _ q108 _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q40 _ _ q130 q14) (Tropic.Mag.rootMark q8 q9)
                   have q251 := Tropic.Lin.ofGood _ _ true q2 false _ _ (@Tropic.spot_intro q8 q28 20 _ 41 rfl rfl) (@Tropic.Op.maxX q8 _ _)
                   have q258 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q8 q28 _ (@Tropic.Lin.rzNeg q8 q28 _ q85) _ (@Tropic.Lin.radd q8 q28 _ _ (@Tropic.spot_intro q8 q28 28 _ 41 rfl rfl) _ _ (Tropic.spot_intro q8 q28 18
                     (a - q2) 41 rfl rfl) q10 _ (@Tropic.spot_intro q8 q28 26 q10 41 rfl rfl) (@Tropic.Op.negRow q8 _))) _ q75
                   have q259 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q10)
                   have q260 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q8 q28 26 q10 41 rfl rfl) q259
                   have q281 := Tropic.Lin.ofGood _ _ true q2 false _ _ (@Tropic.spot_intro q8 q28 29 _ 41 rfl rfl) (@Tropic.Op.maxY q8 _ _)
                   have q297 := Tropic.checked q8 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                     (Tropic.Pack.spot (Nat.pow 41 0)) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.spot (Nat.pow 41 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 3))
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 41 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4)))))))) 41 rfl rfl
                   have q299 := fun (q1 : ¬q5 ≤ Scale.res G step) => have q146 := (fun (q142 : Tropic.Good q8 false false q22) => have q144 := (@Iff.mpr (q143 ≤ q21) (Tropic.Good q8 true true q22) (Tropic.Op.leSub q8 q20 q21)
                     (Tropic.Step.of_zero _ _ true q142) :); (q1 (Iff.mpr (@RTrop.le G q5 (Scale.res G step)) q144) :) :); have q153 := (fun (q149 : q143 = q21) => have q150 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _
                     (@Tropic.Op.eqSub q8 q20 q21) q149) :); have q151 := (@Iff.mpr (q143 ≤ q21) (Tropic.Good q8 true true q22) (Tropic.Op.leSub q8 q20 q21) q150 :); (q1 (Iff.mpr (@RTrop.le G q5 (Scale.res G step)) q151) :) :);
                     have q154 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q5 (Scale.res G step)) (Iff.mpr (@Iff.refl _) q153) :); have q156 := (fun (q148 : ¬Tropic.Cmp q8 (Scale.v G) q13 q22) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q143 - q21))
                     (@Iff.refl _) q154 (@Iff.mpr _ _ (@Iff.refl _) q148) :); have q157 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) _ _ (Tropic.spot_intro q8 q28 11 q22 41 rfl rfl)
                     (Classical.byContradiction q156) q14 (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q160 := (fun (q96 : Tropic.Promo q8 false q22 q24) => have q147 := (Tropic.Step.cmp_link _ q40 _ _
                     (Tropic.Step.promo_cmp _ _ _ _ q96) q146 :); have q158 := (Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q8 q28 11 q22 41 rfl rfl) _ _ (Tropic.spot_intro q8 q28 23 q24 41 rfl rfl)
                     (Tropic.Step.promo_cmp _ _ _ _ q96) q146 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q159 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 23 q24 41 rfl rfl) _ _
                     (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) q141 q147 _ (Tropic.Mag.plus _ _ _ _ q157 _ q158) (@Tropic.checked q8 q28 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q159 :) :); have q161 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                     (Tropic.spot_intro q8 q28 23 q24 41 rfl rfl) q160 :); have q164 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 22))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q162 q163) (Tropic.Pack.spot
                     (Nat.pow 41 23)) q161 :); have q192 := (fun (q168 : Tropic.Promo q8 true q22 (step - q21)) => have q190 := (Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q168) q146 :);
                     have q191 := (Tropic.Mag.forceOut _ _ _ _ _ _ q79 _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) q189 q190 _ (@Tropic.Mag.plus q8 q28 _ _ q157 _ (@Tropic.Mag.weak q8 q28 _ q40 q22 _
                     (Tropic.spot_intro q8 q28 11 q22 41 rfl rfl) _ _ q79 (Tropic.Step.promo_cmp _ _ _ _ q168) q146 (Tropic.Mag.twoMark q8 (Scale.v G)))) (@Tropic.checked q8 q28 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q191 :) :);
                     have q197 := (fun (q195 : Tropic.Good q8 true true q22) => q1 (@Iff.mpr _ _ (@RTrop.le G q5 (Scale.res G step)) (@Iff.mpr _ _ (Tropic.Op.leSub q8 q20 q21) q195)) :); have q208 := (fun
                     (q205 : Tropic.Promo q8 true q22 q24) => have q206 := (Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q205) q146 :); have q207 := (Tropic.Mag.forceOut _ _ _ _ _ _
                     (Tropic.spot_intro q8 q28 23 q24 41 rfl rfl) _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) q141 q206 _ (@Tropic.Mag.plus q8 q28 _ _ q157 _ (@Tropic.Mag.weak q8 q28 _ q40 q22 _
                     (Tropic.spot_intro q8 q28 11 q22 41 rfl rfl) q24 _ (Tropic.spot_intro q8 q28 23 q24 41 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q205) q146 (Tropic.Mag.twoMark q8 (Scale.v G)))) (@Tropic.checked q8 q28 _ 41 rfl rfl) :);
                     (Tropic.Mag.finish _ _ q207 :) :); have q209 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q28 23 q24 41 rfl rfl) q208 :); have q210 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 41 22))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q162 q163) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 23))) q209 :); have q217 := (fun (q66 : ¬Tropic.Cmp q8 q40 q22 q19) => have q166 := (fun
                     (q165 : Tropic.Promo q8 true q22 q19) => q66 (Tropic.Step.promo_cmp _ _ _ _ q165) :); have q167 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q28 10 q19 41 rfl rfl) q166 :);
                     have q193 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10))) q167 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 24))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q79 q192) :); have q199 := (fun
                     (q84 : Tropic.Good q8 false false (Tropic.Op.sub q8 q20 q23)) => have q92 := (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q91 (Tropic.Step.of_zero _ _ true q84) :); have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 41 15))) q92 (Tropic.Pack.spot (Nat.pow 41 20)) q93 :); have q95 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q90) _ q94 :); have q194 := (Tropic.Lin.plus _ _ _ _ _ q95 _
                     (Tropic.Lin.plus _ _ _ _ _ q164 _ q193) :); (Tropic.Lin.finish q8 q28 true q22 true (Tropic.Pack.spot (Nat.pow 41 11)) (Tropic.spot_intro q8 q28 11 q22 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 12)) (Tropic.Pack.spot (Nat.pow 41 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 14)))))
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 15)) (Tropic.Pack.spot (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 11)) (Tropic.Pack.spot (Nat.pow 41 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 18))
                     (Tropic.Pack.spot (Nat.pow 41 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 19)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 20))
                     (Tropic.Pack.spot (Nat.pow 41 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 22)) (Tropic.Pack.spot (Nat.pow 41 2))) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 41 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 23)) (Tropic.Pack.spot (Nat.pow 41 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 41 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 10)) (Tropic.Pack.spot (Nat.pow 41 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4)))) (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 24)) (Tropic.Pack.spot (Nat.pow 41 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15)))
                     (Tropic.Pack.spot (Nat.pow 41 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 22))) (Tropic.Pack.spot (Nat.pow 41 23))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 41 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 24)))))) q194 0 (@Tropic.checked q8 q28 _ 41 rfl rfl) q197 :) :); have q200 := (Tropic.Step.of_zero _ (Tropic.Op.sub q8 q20 q25) true
                     (Tropic.Op.maxComp q8 q23 q25 q199) :); have q201 := (Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q8 q28 27 _ 41 rfl rfl) q200 :); have q203 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 41 27))) q201 (Tropic.Pack.spot (Nat.pow 41 29)) q202 :); have q204 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q83) _ q203 :); have q215 := (fun (q67 : ¬Tropic.Promo q8 false q22 q19) =>
                     have q211 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q28 10 q19 41 rfl rfl) q67 :); have q212 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 10)) q211 (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 41 24))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q79 q192) :); have q213 := (Tropic.Lin.plus _ _ _ _ _ q204 _ (Tropic.Lin.plus _ _ _ _ _ q210 _ q212) :); (Tropic.Lin.finish q8 q28 true q22 true (Tropic.Pack.spot
                     (Nat.pow 41 11)) (Tropic.spot_intro q8 q28 11 q22 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 41 12)) (Tropic.Pack.spot (Nat.pow 41 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 25)) (Tropic.Pack.spot
                     (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 26)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 27)) (Tropic.Pack.spot (Nat.pow 41 25))) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 41 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 11)) (Tropic.Pack.spot (Nat.pow 41 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 41 16))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 18)) (Tropic.Pack.spot (Nat.pow 41 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 19))))))))
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 28)) (Tropic.Pack.spot (Nat.pow 41 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 26)))) (Tropic.Pack.plus
                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 29)) (Tropic.Pack.spot (Nat.pow 41 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 21))))) (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.spot (Nat.pow 41 22)) (Tropic.Pack.spot (Nat.pow 41 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 21)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 23))
                     (Tropic.Pack.spot (Nat.pow 41 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 10)) (Tropic.Pack.spot
                     (Nat.pow 41 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 24)) (Tropic.Pack.spot (Nat.pow 41 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 41 2)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 27))) (Tropic.Pack.spot (Nat.pow 41 29)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 41 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 23)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 24)))))) q213 0
                     (@Tropic.checked q8 q28 _ 41 rfl rfl) q197 :) :); have q216 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q215) :); (q66 q216 :) :); have q218 := (Tropic.Step.cmp_link _ _ _ _
                     (Classical.byContradiction q217) q146 :); have q220 := (fun (q65 : ¬Tropic.Cmp q8 (Scale.v G) q13 q19) => have q219 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 10 q19 41 rfl rfl) _ _
                     (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) q65 q218 _ (@Tropic.Mag.plus q8 q28 _ _ q157 _ (@Tropic.Mag.weak q8 q28 _ q40 q22 _ (Tropic.spot_intro q8 q28 11 q22 41 rfl rfl) q19 _
                     (Tropic.spot_intro q8 q28 10 q19 41 rfl rfl) (Classical.byContradiction q217) q146 (Tropic.Mag.twoMark q8 (Scale.v G)))) (@Tropic.checked q8 q28 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q219 :) :); have q222 := (fun
                     (q64 : Tropic.Cmp q8 (Scale.v G) q2 q13) => @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q13 q19) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) q64) (Classical.byContradiction q220) :); have q226 := (fun
                     (q39 : ¬Tropic.Cmp q8 q40 q15 q2) => have q223 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q28 _ _ (@Tropic.Mag.ofUnit q8 q28 _ _ q29) _ (@Tropic.Mag.marked q8 q28 _ q15 _ (@Tropic.spot_intro q8 q28 9 _ 41 rfl rfl)
                     (@Tropic.Mag.leftMark q8 _ q15 _ q42))) _ (@Tropic.Mag.plus q8 q28 _ _ (@Tropic.Mag.weak q8 q28 _ q40 q15 _ (Tropic.spot_intro q8 q28 3 q15 41 rfl rfl) _ _ (@Tropic.spot_intro q8 q28 9 _ 41 rfl rfl)
                     (@Tropic.Step.cost_lb q8 q15) (@Tropic.Step.cmp_z q8 q9 q15 q13 q37) q51) _ (@Tropic.Mag.strong q8 q28 _ q40 q2 _ (Tropic.spot_intro q8 q28 4 q2 41 rfl rfl) q15 _ (Tropic.spot_intro q8 q28 3 q15 41 rfl rfl) q39
                     (@Tropic.Step.cmp_z q8 _ q2 q13 q222))) :); have q224 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) _ _ (Tropic.spot_intro q8 q28 4 q2 41 rfl rfl) q222 q14 _ q223
                     (@Tropic.checked q8 q28 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q63 q224) :) :); have q227 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 3 q15 41 rfl rfl) _ _
                     (Tropic.spot_intro q8 q28 4 q2 41 rfl rfl) (Classical.byContradiction q226) (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.twoMark q8 q15) :); have q246 := (fun (q229 : Tropic.Promo q8 false q2 a) =>
                     have q230 := (Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q229) (Tropic.Step.cmp_z _ _ _ _ q222) :); have q238 := (fun (q232 : Tropic.Cmp q8 q40 q26 q13) => have q233 := (Tropic.Mag.weak _ _ _ _ _ _
                     (Tropic.spot_intro q8 q28 19 a 41 rfl rfl) _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) ma q230 (@Tropic.Mag.forceMark q8 q28 q40 _ _ (Tropic.spot_intro q8 q28 30 q26 41 rfl rfl) _
                     (@Tropic.Mag.plus q8 q28 q40 _ q110 _ (@Tropic.Mag.weak q8 q28 q40 q40 q26 _ (Tropic.spot_intro q8 q28 30 q26 41 rfl rfl) q13 _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) q232 q113 (Tropic.Mag.rootMark q8 q40)))
                     (@Tropic.checked q8 q28 _ 41 rfl rfl)) :); have q234 := (Tropic.Mag.plus _ _ _ _ q233 _ (@Tropic.Mag.plus q8 q28 q40 _ (@Tropic.Mag.weak q8 q28 q40 q40 q15 _ (Tropic.spot_intro q8 q28 3 q15 41 rfl rfl) q2 _
                     (Tropic.spot_intro q8 q28 4 q2 41 rfl rfl) (Classical.byContradiction q226) (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.rootMark q8 q40)) _ (@Tropic.Mag.weak q8 q28 q40 q40 q2 _
                     (Tropic.spot_intro q8 q28 4 q2 41 rfl rfl) a _ (Tropic.spot_intro q8 q28 19 a 41 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q229) (Tropic.Step.cmp_z _ _ _ _ q222) (Tropic.Mag.rootMark q8 q40))) :);
                     have q237 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) _ _ (Tropic.spot_intro q8 q28 3 q15 41 rfl rfl) q235 q14 _ q234 q236 :); (Tropic.Mag.finish _ _ q237 :) :);
                     have q239 := (Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q8 q28 30 q26 41 rfl rfl) _ _ q108 (Tropic.Step.cost_ub _ _ q238) q113 (Tropic.Mag.twoMark q8 q9) :); have q241 := (Tropic.Mag.plus _ _ _ _ q231 _
                     (Tropic.Mag.plus _ _ _ _ q239 _ q240) :); have q242 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q28 30 q26 41 rfl rfl) _ q241 (@Tropic.checked q8 q28 _ 41 rfl rfl) :);
                     have q243 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 19 a 41 rfl rfl) _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) ma q230 q242 :); have q244 := (Tropic.Mag.plus _ _ _ _ q243 _
                     (@Tropic.Mag.plus q8 q28 q9 _ (@Tropic.Mag.weak q8 q28 q9 q40 q15 _ (Tropic.spot_intro q8 q28 3 q15 41 rfl rfl) q2 _ (Tropic.spot_intro q8 q28 4 q2 41 rfl rfl) (Classical.byContradiction q226)
                     (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.twoMark q8 q9)) _ (@Tropic.Mag.weak q8 q28 q9 q40 q2 _ (Tropic.spot_intro q8 q28 4 q2 41 rfl rfl) a _ (Tropic.spot_intro q8 q28 19 a 41 rfl rfl)
                     (Tropic.Step.promo_cmp _ _ _ _ q229) (Tropic.Step.cmp_z _ _ _ _ q222) (Tropic.Mag.twoMark q8 q9))) :); have q245 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) _ _
                     (Tropic.spot_intro q8 q28 3 q15 41 rfl rfl) q37 q14 _ q244 q236 :); (Tropic.Mag.finish _ _ q245 :) :); have q247 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q28 19 a 41 rfl rfl) q246 :);
                     have q248 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q28 _ q2 _ (@Tropic.Lin.rzPlus q8 q28 _ q85 _ q88)) (Tropic.Pack.spot (Nat.pow 41 19)) q247 :); have q289 := (fun (q254 : ¬Tropic.Good q8 true true q2) =>
                     have q255 := (Tropic.Step.promo_intro _ _ _ _ (Classical.byContradiction q226) q254 :); have q256 := (Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q8 q28 3 q15 41 rfl rfl) _ _
                     (Tropic.spot_intro q8 q28 4 q2 41 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q255) (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.twoMark q8 q15) :); have q262 := (Tropic.Step.cmp_link _ q40 _ _
                     (Tropic.Step.promo_cmp _ _ _ _ q255) (Tropic.Step.cmp_z _ _ _ _ q37) :); have q275 := (fun (q261 : Tropic.Promo q8 true q2 a) => have q263 := (Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q261) q262 :);
                     have q268 := (fun (q264 : Tropic.Cmp q8 q40 q26 q13) => have q265 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 19 a 41 rfl rfl) _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) ma q263
                     (@Tropic.Mag.forceMark q8 q28 q40 _ _ (Tropic.spot_intro q8 q28 30 q26 41 rfl rfl) _ (@Tropic.Mag.plus q8 q28 q40 _ q110 _ (@Tropic.Mag.weak q8 q28 q40 q40 q26 _ (Tropic.spot_intro q8 q28 30 q26 41 rfl rfl) q13 _
                     (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) q264 q113 (Tropic.Mag.rootMark q8 q40))) (@Tropic.checked q8 q28 _ 41 rfl rfl)) :); have q266 := (Tropic.Mag.plus _ _ _ _ q265 _ (@Tropic.Mag.plus q8 q28 q40 _
                     (@Tropic.Mag.weak q8 q28 q40 q40 q15 _ (Tropic.spot_intro q8 q28 3 q15 41 rfl rfl) q2 _ (Tropic.spot_intro q8 q28 4 q2 41 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q255) (Tropic.Step.cmp_z _ _ _ _ q37)
                     (Tropic.Mag.rootMark q8 q40)) _ (@Tropic.Mag.weak q8 q28 q40 q40 q2 _ (Tropic.spot_intro q8 q28 4 q2 41 rfl rfl) a _ (Tropic.spot_intro q8 q28 19 a 41 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q261) q262
                     (Tropic.Mag.rootMark q8 q40))) :); have q267 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) _ _ (Tropic.spot_intro q8 q28 3 q15 41 rfl rfl) q235 q14 _ q266 q236 :);
                     (Tropic.Mag.finish _ _ q267 :) :); have q269 := (Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q8 q28 30 q26 41 rfl rfl) _ _ q108 (Tropic.Step.cost_ub _ _ q268) q113 (Tropic.Mag.twoMark q8 q9) :);
                     have q270 := (Tropic.Mag.plus _ _ _ _ q231 _ (Tropic.Mag.plus _ _ _ _ q269 _ q240) :); have q271 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q28 30 q26 41 rfl rfl) _ q270
                     (@Tropic.checked q8 q28 _ 41 rfl rfl) :); have q272 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 19 a 41 rfl rfl) _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) ma q263 q271 :);
                     have q273 := (Tropic.Mag.plus _ _ _ _ q272 _ (@Tropic.Mag.plus q8 q28 q9 _ (@Tropic.Mag.weak q8 q28 q9 q40 q15 _ (Tropic.spot_intro q8 q28 3 q15 41 rfl rfl) q2 _ (Tropic.spot_intro q8 q28 4 q2 41 rfl rfl)
                     (Tropic.Step.promo_cmp _ _ _ _ q255) (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.twoMark q8 q9)) _ (@Tropic.Mag.weak q8 q28 q9 q40 q2 _ (Tropic.spot_intro q8 q28 4 q2 41 rfl rfl) a _
                     (Tropic.spot_intro q8 q28 19 a 41 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q261) q262 (Tropic.Mag.twoMark q8 q9))) :); have q274 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) _ _
                     (Tropic.spot_intro q8 q28 3 q15 41 rfl rfl) q37 q14 _ q273 q236 :); (Tropic.Mag.finish _ _ q274 :) :); have q276 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q28 19 a 41 rfl rfl) q275 :);
                     have q277 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 26)) q260 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 19))) q276 :); have q278 := (Tropic.Lin.plus _ _ _ _ _
                     (Tropic.Lin.ofZero _ _ true q2 _ q258) _ q277 :); have q284 := (fun (q257 : ¬Tropic.Cmp q8 q40 q2 q16) => have q279 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q28 2 q16 41 rfl rfl) q257 :);
                     have q280 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2))) q279 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 22))) (@Tropic.Lin.ofGood q8 q28 _ q2 _ _ _ q162 q163) :);
                     have q282 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 29)) q281 _ q280 :); (Tropic.Lin.finish q8 q28 true q2 true (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.spot_intro q8 q28 4 q2 41 rfl rfl)
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 18)) (Tropic.Pack.spot (Nat.pow 41 4))) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 41 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 28)) (Tropic.Pack.spot (Nat.pow 41 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 26))))) (Tropic.Pack.plus
                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 29)) (Tropic.Pack.spot (Nat.pow 41 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 21))))) (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.spot (Nat.pow 41 22)) (Tropic.Pack.spot (Nat.pow 41 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 21)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 26)) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 41 19))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 29)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 22))))))
                     (Tropic.Lin.plus _ _ _ _ _ q278 _ q282) 0 (@Tropic.checked q8 q28 _ 41 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q255) :) :); have q285 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 4 q2 41 rfl rfl) _ _
                     (Tropic.spot_intro q8 q28 2 q16 41 rfl rfl) (Classical.byContradiction q284) q262 (Tropic.Mag.twoMark q8 q15) :); have q286 := (Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.plus _ _ _ _ q256 _ q285) :);
                     have q287 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q30 _ q35) _ q286 :); have q288 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) _ _ q31 q33 q14 _ q287
                     (@Tropic.checked q8 q28 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q288 :) :); have q291 := (fun (q253 : Tropic.Good q8 true false q2) => have q290 := (Tropic.Step.sign_zero _ _ q253 (Classical.byContradiction q289) :);
                     (Tropic.Step.cmp_z _ _ _ _ q222 q290 :) :); have q293 := (fun (q228 : ¬Tropic.Cmp q8 q40 q2 q16) => have q249 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q28 2 q16 41 rfl rfl) q228 :);
                     have q250 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2))) q249 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 22))) (@Tropic.Lin.ofGood q8 q28 _ q2 _ _ _ q162 q163) :);
                     have q252 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 20)) q251 _ q250 :); (Tropic.Lin.finish q8 q28 true q2 false (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.spot_intro q8 q28 4 q2 41 rfl rfl)
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 18)) (Tropic.Pack.spot (Nat.pow 41 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 19))))
                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 20)) (Tropic.Pack.spot (Nat.pow 41 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 21))))) (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 22)) (Tropic.Pack.spot (Nat.pow 41 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 21)))))) (Tropic.Pack.spot (Nat.pow 41 19))) (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 41 20)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 22)))))) (Tropic.Lin.plus _ _ _ _ _ q248 _ q252) 0
                     (@Tropic.checked q8 q28 _ 41 rfl rfl) q291 :) :); have q294 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 4 q2 41 rfl rfl) _ _ (Tropic.spot_intro q8 q28 2 q16 41 rfl rfl) (Classical.byContradiction q293)
                     (Tropic.Step.cmp_z _ _ _ _ q222) (Tropic.Mag.twoMark q8 q15) :); have q295 := (Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.plus _ _ _ _ q227 _ q294) :); have q296 := (Tropic.Mag.plus _ _ _ _
                     (Tropic.Mag.plus _ _ _ _ q30 _ q35) _ q295 :); have q298 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q13 41 rfl rfl) _ _ q31 q33 q14 _ q296 q297 :); (Tropic.Mag.finish _ _ q298 :)
                   exact Classical.byContradiction q299)
  have t := shake_avg (lx := by exact fun I => Plot.app (lx I) (legal_auto (round v) I)) (ly := by exact fun I => Plot.app (lx I) (legal_auto (round w) I)) (mx := by exact fun I => Plot.app (lx I) (legal_auto (round v) I))
    (my := by exact fun I => Plot.app (lx I) (legal_auto (round w) I)) pos (fun l => close_self (box (round v) l))
    (fun l => close_self (box (round w) l)) (by (set_option backward.isDefEq.respectTransparency false in
                                                 rename_i qi1
                                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                 let q5 := Q 508000000
                                                 let q6 := Tropic.Step.one q4
                                                 let q8 := Q 502900000
                                                 let q9 := Tropic.Step.zero q4
                                                 have q11 := fun (q7 : Tropic.Good q4 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q4 true true q8) (Tropic.Op.ltNot q4 q9 q8) (@And.left _ _ (@Q_large _))
                                                   (Tropic.Step.of_zero q4 q8 true q7)
                                                 have q12 := Tropic.Step.cmp_link q4 (Scale.v precision) q8 q6 (@And.right _ _ (@QS_cmp _)) q11
                                                 have q13 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q5 (Q 508500000)) (Q 509999999)) (Scale.v G))
                                                 have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13)
                                                 let q15 := Scale.R.val (Scale.res G certRadius)
                                                 let q16 := Slack 600000000
                                                 let q17 := Tropic.Step.cost q4 (Scale.v precision)
                                                 have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                 let q19 := Scale.R.val (Scale.res G a)
                                                 let q20 := a - q19
                                                 let q21 := Tropic.Op.neg q4 q19
                                                 let q22 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 11 (Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => certRadius - q15) (Tropic.fork q4 1 (fun h => q6)
                                                                                    fun h => q5)) (Tropic.fork q4 3 (fun h => Q 508500000) (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Q 508500000)) fun h => Q 509999999)))
                                                                                    (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 (Q 509999999)) (Tropic.fork q4 7 (fun h => q16) fun h => Tropic.Step.cost q4 q5))
                                                                                    (Tropic.fork q4 9 (fun h => q15) (Tropic.fork q4 10 (fun h => q17) fun h => Scale.v precision)))) (Tropic.fork q4 17 (Tropic.fork q4 14 (Tropic.fork q4 12
                                                   (fun h => a) (Tropic.fork q4 13 (fun h => q8) fun h => 2)) (Tropic.fork q4 15 (fun h => Tropic.Op.sub q4 2 (Scale.v precision)) (Tropic.fork q4 16 (fun h => q19) fun h => q20)))
                                                   (Tropic.fork q4 20 (Tropic.fork q4 18 (fun h => Tropic.Op.sub q4 |q19| q19) (Tropic.fork q4 19 (fun h => |q19|) fun h => Tropic.Op.sub q4 |q19| q15)) (Tropic.fork q4 21 (fun h => q21)
                                                   (Tropic.fork q4 22 (fun h => q9) fun h => Tropic.Op.sub q4 |q19| q21)))) }
                                                 have q23 := Tropic.spot_intro q4 q22 4 (Tropic.Step.cost q4 (Q 508500000)) 19 rfl rfl
                                                 have q24 := Tropic.Mag.marked _ _ _ _ _ q23 (Tropic.Mag.rightMark _ _ _ _ q14)
                                                 have q25 := Tropic.spot_intro q4 q22 3 (Q 508500000) 19 rfl rfl
                                                 have q26 := @Nat.le_of_ble_eq_true (Nat.succ 508000000) 508500000 rfl
                                                 have q27 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 508500000) q6) (@Iff.refl _) (Q_gap q26)
                                                 let q28 := Tropic.Step.two q4
                                                 have q29 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q5 (Q 508500000)) (Q 509999999)) (Scale.v G))
                                                 have q30 := Tropic.Mag.weak _ _ _ q28 _ _ q25 _ _ q23 (Tropic.Step.cost_lb q4 (Q 508500000)) (Tropic.Step.cmp_z _ _ _ _ q27) q29
                                                 have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 1 q6 19 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q24 _ q30)
                                                 have q32 := Tropic.checked q4 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 19 3))))))) 19 rfl rfl
                                                 have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) _ _ q25 q27 q12 _ q31 q32
                                                 have q34 := Tropic.spot_intro q4 q22 5 (Q 509999999) 19 rfl rfl
                                                 have q35 := @Nat.le_of_ble_eq_true (Nat.succ 508500000) 509999999 rfl
                                                 have q36 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 508500000) (Q 509999999) q6) (@Iff.refl _) (Q_gap q35)
                                                 have q37 := Tropic.Mag.weak _ _ _ q28 _ _ q34 _ _ (@Tropic.spot_intro q4 q22 6 _ 19 rfl rfl) (Tropic.Step.cost_lb q4 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q36) q29
                                                 have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q22 _ _ _ (@Tropic.spot_intro q4 q22 6 _ 19 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13))) _ q37
                                                 have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q22 _ _ (@Tropic.Mag.ofOne q4 q22 _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl))) _ q38
                                                 have q40 := Tropic.checked q4 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 19 5))))))) 19 rfl rfl
                                                 have q41 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) _ _ q34 q36 q12 _ q39 q40
                                                 have q42 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 509999999) q16 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                 have q45 := fun (q43 : Tropic.Good q4 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q4 true true q16) (Tropic.Op.ltNot q4 q9 q16) (@And.left _ _ (@Slack_growth _))
                                                   (Tropic.Step.of_zero q4 q16 true q43)
                                                 have q46 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 7 q16 19 rfl rfl) _ _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) (@tall _ qi1) q45 (@Tropic.Mag.rightMark q4 _ _ _ q13)
                                                 have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) _ _ (Tropic.spot_intro q4 q22 7 q16 19 rfl rfl) q42 q12 _ q46 (@Tropic.checked q4 q22 _ 19 rfl rfl)
                                                 have q48 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q41) q47
                                                 have q49 := @Nat.le_of_ble_eq_true (Nat.succ 502900000) 508000000 rfl
                                                 have q50 := @Iff.mp _ (¬Tropic.Cmp q4 q8 q5 q6) (@Iff.refl _) (Q_gap q49)
                                                 have q51 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q4 q22 2 q5 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q22 8 _ 19 rfl rfl) (Tropic.Step.cost_lb q4 q5)
                                                   (Tropic.Step.cmp_z _ _ _ _ q50) q29
                                                 have q52 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q22 _ q5 _ (@Tropic.spot_intro q4 q22 8 _ 19 rfl rfl) (@Tropic.Mag.leftMark q4 _ q5 _ q14)) _ q51
                                                 have q53 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q22 _ _ (@Tropic.Mag.ofOne q4 q22 _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl))) _ q52
                                                 have q56 := fun (q2 : ¬Tropic.Cmp q4 (Scale.v G) q5 q6) => have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) _ _
                                                   (Tropic.spot_intro q4 q22 2 q5 19 rfl rfl) q2 q12 _ q53 (@Tropic.checked q4 q22 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q54) :)
                                                 have q57 := Tropic.Op.impApp _ _ (@Scale.res_approx G certRadius) (Classical.byContradiction q56)
                                                 have q58 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q6 (certRadius - q15)) (@Iff.refl _) q57
                                                 have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q22 _ _ (@Tropic.spot_intro q4 q22 23 _ 19 rfl rfl) q21 _ (@Tropic.spot_intro q4 q22 21 q21 19 rfl rfl) _ _
                                                   (@Tropic.spot_intro q4 q22 19 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ q21)) _ (@Tropic.Lin.rzNeg q4 q22 _ (@Tropic.Lin.radd q4 q22 _ _ (@Tropic.spot_intro q4 q22 20 _ 19 rfl rfl) q15 _
                                                   (Tropic.spot_intro q4 q22 9 q15 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q22 19 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ q15)))
                                                 have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q22 _ (@Tropic.Lin.radd q4 q22 q21 _ (@Tropic.spot_intro q4 q22 21 q21 19 rfl rfl) q19 _
                                                   (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) q9 _ (@Tropic.spot_intro q4 q22 22 q9 19 rfl rfl) (@Tropic.Op.negRow q4 q19))) _ q63
                                                 have q65 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q9)
                                                 have q66 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q4 q22 22 q9 19 rfl rfl) q65
                                                 have q67 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q64) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 22))) q66
                                                 have q70 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q22 _ _ (@Tropic.spot_intro q4 q22 18 _ 19 rfl rfl) q19 _ (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) _ _
                                                   (@Tropic.spot_intro q4 q22 19 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ q19)) _ (@Tropic.Lin.rzNeg q4 q22 _ (@Tropic.Lin.radd q4 q22 _ _ (@Tropic.spot_intro q4 q22 20 _ 19 rfl rfl) q15 _
                                                   (Tropic.spot_intro q4 q22 9 q15 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q22 19 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ q15)))
                                                 have q78 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl)
                                                 have q79 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q78)
                                                 have q80 := Tropic.spot_intro q4 q22 11 (Scale.v precision) 19 rfl rfl
                                                 have q82 := Tropic.Mag.ofUnit _ _ q28 _ (Tropic.Mag.negUnit _ _ _ q78)
                                                 have q85 := fun (q83 : Tropic.Good q4 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q83)
                                                 have q90 := @Iff.mp _ (¬Tropic.Cmp q4 q28 q5 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                 have q91 := Tropic.checked q4 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 16))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))))))) 19 rfl rfl
                                                 have q96 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q4 q22 _ (@Tropic.Lin.rscale q4 q22 _ _ (@Tropic.spot_intro q4 q22 14 _ 19 rfl rfl) q6 _
                                                   (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q22 _ _ (@Tropic.spot_intro q4 q22 15 _ 19 rfl rfl) _ _ q80 _ _
                                                   (@Tropic.spot_intro q4 q22 14 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                                 have q97 := Tropic.spot_intro q4 q22 15 (Tropic.Op.sub q4 2 (Scale.v precision)) 19 rfl rfl
                                                 have q98 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v precision))) (Tropic.Op.leSub q4 2 (Scale.v precision)) (Scale.two_le (QS 502900000))
                                                 have q101 := fun (q95 : ¬Tropic.Promo q4 true q6 (Scale.v precision)) => have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))
                                                   (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q80 q95) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q97 q98) :);
                                                   (Tropic.Lin.finish q4 q22 true q6 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                      (Tropic.Pack.spot (Nat.pow 19 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 15))
                                                      (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 19 15))))) (Tropic.Lin.plus _ _ _ _ _ q96 _ q99) 1 (@Tropic.checked q4 q22 _ 19 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                 have q102 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q101)
                                                 have q103 := Tropic.Mag.weak _ _ _ _ _ _ q80 _ _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q28 _ _ q102 q12) (Tropic.Mag.rootMark q4 q8)
                                                 have q116 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q4 q22 _ (@Tropic.Lin.radd q4 q22 q20 _ (Tropic.spot_intro q4 q22 17 q20 19 rfl rfl) q19 _
                                                   (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) a _ (Tropic.spot_intro q4 q22 12 a 19 rfl rfl) (@Tropic.Op.subRow q4 a q19)))
                                                 have q137 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) _ _ (Tropic.spot_intro q4 q22 2 q5 19 rfl rfl) q90 q12
                                                 have q189 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q22 _ (@Tropic.Lin.radd q4 q22 q21 _ (@Tropic.spot_intro q4 q22 21 q21 19 rfl rfl) q19 _
                                                   (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) q9 _ (Tropic.spot_intro q4 q22 22 q9 19 rfl rfl) (@Tropic.Op.negRow q4 q19))) _ (@Tropic.Lin.radd q4 q22 _ _
                                                   (@Tropic.spot_intro q4 q22 23 _ 19 rfl rfl) q21 _ (@Tropic.spot_intro q4 q22 21 q21 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q22 19 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ q21))
                                                 have q190 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q22 17 q20 19 rfl rfl) _ _ (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) _ _ (Tropic.spot_intro q4 q22 12 a 19 rfl rfl)
                                                   (Tropic.Op.subRow q4 a q19)
                                                 have q191 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q22 _ (@Tropic.Lin.radd q4 q22 _ _ (@Tropic.spot_intro q4 q22 20 _ 19 rfl rfl) q15 _ (Tropic.spot_intro q4 q22 9 q15 19 rfl rfl) _ _
                                                   (@Tropic.spot_intro q4 q22 19 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ q15))) _ q190
                                                 have q192 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q189 _ q191)
                                                 have q198 := @Iff.mp _ (¬Tropic.Cmp q4 q28 q8 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                 have q199 := Tropic.checked q4 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) 19 rfl rfl
                                                 have q201 := fun (q196 : Tropic.Cmp q4 q28 q17 q6) => have q197 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 13 q8 19 rfl rfl) _ _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl)
                                                   (@And.right _ _ (@QS_cmp _)) q11 (@Tropic.Mag.forceMark q4 q22 q28 _ _ (Tropic.spot_intro q4 q22 10 q17 19 rfl rfl) _ (@Tropic.Mag.plus q4 q22 q28 _ q82 _
                                                   (@Tropic.Mag.weak q4 q22 q28 q28 q17 _ (Tropic.spot_intro q4 q22 10 q17 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) q196 q85 (Tropic.Mag.rootMark q4 q28)))
                                                   (@Tropic.checked q4 q22 _ 19 rfl rfl)) :); have q200 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) _ _
                                                   (Tropic.spot_intro q4 q22 13 q8 19 rfl rfl) q198 q12 _ q197 q199 :); (Tropic.Mag.finish _ _ q200 :)
                                                 have q202 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q4 q22 10 q17 19 rfl rfl) _ _ q80 (Tropic.Step.cost_ub _ _ q201) q85 (Tropic.Mag.twoMark q4 q8)
                                                 have q203 := Tropic.Mag.plus _ _ _ _ q79 _ (Tropic.Mag.plus _ _ _ _ q202 _ q103)
                                                 have q204 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q22 10 q17 19 rfl rfl) _ q203 (@Tropic.checked q4 q22 _ 19 rfl rfl)
                                                 have q221 := Tropic.spot_intro q4 q22 0 (certRadius - q15) 19 rfl rfl
                                                 have q229 := fun (q1 : ¬|Scale.res G a| ≤ Scale.res G certRadius) => have q149 := (fun (q147 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 |q19| q15)) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _)
                                                   (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q15) (@Tropic.Step.sign_cover q4 _ q147))) :); have q150 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q4 q22 20 _ 19 rfl rfl)
                                                   (Classical.byContradiction q149) :); have q219 := (fun (q60 : Tropic.Promo q4 true q5 q15) => have q141 := (Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q60)
                                                   (Tropic.Step.cmp_z _ _ _ _ q50) :); have q144 := (fun (q71 : Tropic.Promo q4 true q15 q19) => have q140 := (fun (q72 : Tropic.Cmp q4 q28 q5 q19) =>
                                                   have q74 := (Tropic.Step.promo_intro _ _ _ _ q72 (Tropic.Step.promo_sign _ _ _ _ q71) :); have q75 := (Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q74)
                                                   (Tropic.Step.cmp_z _ _ _ _ q50) :); have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) _ _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) (@Scale.R.mod G
                                                   (Scale.res G a)) q75 (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q109 := (fun (q77 : Tropic.Cmp q4 q28 q19 a) => have q93 := (fun (q81 : Tropic.Cmp q4 q28 q17 q6) =>
                                                   have q86 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 10 q17 19 rfl rfl) _ _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) q81 q85 (Tropic.Mag.rootMark q4 q28) :);
                                                   have q87 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q22 10 q17 19 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q82 _ q86) (@Tropic.checked q4 q22 _ 19 rfl rfl) :);
                                                   have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 12 a 19 rfl rfl) _ _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) ma (Tropic.Step.cmp_link _ _ _ _ q77 q75) q87 :);
                                                   have q89 := (Tropic.Mag.plus _ _ _ _ q88 _ (@Tropic.Mag.plus q4 q22 q28 _ (@Tropic.Mag.weak q4 q22 q28 q28 q5 _ (Tropic.spot_intro q4 q22 2 q5 19 rfl rfl) q19 _
                                                   (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q74) (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.rootMark q4 q28)) _ (@Tropic.Mag.weak q4 q22 q28 q28 q19 _
                                                   (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) a _ (Tropic.spot_intro q4 q22 12 a 19 rfl rfl) q77 q75 (Tropic.Mag.rootMark q4 q28))) :); have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) _ _ (Tropic.spot_intro q4 q22 2 q5 19 rfl rfl) q90 q12 _ q89 q91 :); (Tropic.Mag.finish _ _ q92 :) :); have q94 := (Tropic.Mag.weak _ _ _ q28 _ _
                                                   (Tropic.spot_intro q4 q22 10 q17 19 rfl rfl) _ _ q80 (Tropic.Step.cost_ub _ _ q93) q85 (Tropic.Mag.twoMark q4 q8) :); have q104 := (Tropic.Mag.plus _ _ _ _ q79 _
                                                   (Tropic.Mag.plus _ _ _ _ q94 _ q103) :); have q105 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q22 10 q17 19 rfl rfl) _ q104 (@Tropic.checked q4 q22 _ 19 rfl rfl) :);
                                                   have q106 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 12 a 19 rfl rfl) _ _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) ma (Tropic.Step.cmp_link _ _ _ _ q77 q75) q105 :);
                                                   have q107 := (Tropic.Mag.plus _ _ _ _ q106 _ (@Tropic.Mag.plus q4 q22 q8 _ (@Tropic.Mag.weak q4 q22 q8 q28 q5 _ (Tropic.spot_intro q4 q22 2 q5 19 rfl rfl) q19 _
                                                   (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q74) (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.twoMark q4 q8)) _ (@Tropic.Mag.weak q4 q22 q8 q28 q19 _
                                                   (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) a _ (Tropic.spot_intro q4 q22 12 a 19 rfl rfl) q77 q75 (Tropic.Mag.twoMark q4 q8))) :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) _ _ (Tropic.spot_intro q4 q22 2 q5 19 rfl rfl) q50 q12 _ q107 q91 :); (Tropic.Mag.finish _ _ q108 :) :); have q112 := (fun (q73 : ¬Tropic.Cmp q4
                                                   (Scale.v G) a q6) => have q110 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q4 q22 12 a 19 rfl rfl) _ _ (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) q109
                                                   (Tropic.Step.cmp_z _ _ _ _ q73) :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) _ _ (Tropic.spot_intro q4 q22 12 a 19 rfl rfl) q73 q12 _
                                                   (Tropic.Mag.plus _ _ _ _ q76 _ q110) (@Tropic.checked q4 q22 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q111 :) :); have q113 := (Tropic.Op.impApp _ _ (@Scale.res_approx G a)
                                                   (Classical.byContradiction q112) :); have q114 := (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q6 q20) (@Iff.refl _) q113 :); have q130 := (fun (q117 : Tropic.Promo q4 true q19 a) =>
                                                   have q118 := (Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q117) q75 :); have q123 := (fun (q119 : Tropic.Cmp q4 q28 q17 q6) => have q120 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q4 q22 12 a 19 rfl rfl) _ _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) ma q118 (@Tropic.Mag.forceMark q4 q22 q28 _ _ (Tropic.spot_intro q4 q22 10 q17 19 rfl rfl) _
                                                   (@Tropic.Mag.plus q4 q22 q28 _ q82 _ (@Tropic.Mag.weak q4 q22 q28 q28 q17 _ (Tropic.spot_intro q4 q22 10 q17 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) q119 q85
                                                   (Tropic.Mag.rootMark q4 q28))) (@Tropic.checked q4 q22 _ 19 rfl rfl)) :); have q121 := (Tropic.Mag.plus _ _ _ _ q120 _ (@Tropic.Mag.plus q4 q22 q28 _ (@Tropic.Mag.weak q4 q22 q28 q28 q5 _
                                                   (Tropic.spot_intro q4 q22 2 q5 19 rfl rfl) q19 _ (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q74) (Tropic.Step.cmp_z _ _ _ _ q50)
                                                   (Tropic.Mag.rootMark q4 q28)) _ (@Tropic.Mag.weak q4 q22 q28 q28 q19 _ (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) a _ (Tropic.spot_intro q4 q22 12 a 19 rfl rfl)
                                                   (Tropic.Step.promo_cmp _ _ _ _ q117) q75 (Tropic.Mag.rootMark q4 q28))) :); have q122 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) _ _
                                                   (Tropic.spot_intro q4 q22 2 q5 19 rfl rfl) q90 q12 _ q121 q91 :); (Tropic.Mag.finish _ _ q122 :) :); have q124 := (Tropic.Mag.weak _ _ _ q28 _ _
                                                   (Tropic.spot_intro q4 q22 10 q17 19 rfl rfl) _ _ q80 (Tropic.Step.cost_ub _ _ q123) q85 (Tropic.Mag.twoMark q4 q8) :); have q125 := (Tropic.Mag.plus _ _ _ _ q79 _
                                                   (Tropic.Mag.plus _ _ _ _ q124 _ q103) :); have q126 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q22 10 q17 19 rfl rfl) _ q125 (@Tropic.checked q4 q22 _ 19 rfl rfl) :);
                                                   have q127 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 12 a 19 rfl rfl) _ _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) ma q118 q126 :);
                                                   have q128 := (Tropic.Mag.plus _ _ _ _ q127 _ (@Tropic.Mag.plus q4 q22 q8 _ (@Tropic.Mag.weak q4 q22 q8 q28 q5 _ (Tropic.spot_intro q4 q22 2 q5 19 rfl rfl) q19 _
                                                   (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q74) (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.twoMark q4 q8)) _ (@Tropic.Mag.weak q4 q22 q8 q28 q19 _
                                                   (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) a _ (Tropic.spot_intro q4 q22 12 a 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q117) q75 (Tropic.Mag.twoMark q4 q8))) :);
                                                   have q129 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) _ _ (Tropic.spot_intro q4 q22 2 q5 19 rfl rfl) q50 q12 _ q128 q91 :);
                                                   (Tropic.Mag.finish _ _ q129 :) :); have q131 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q22 12 a 19 rfl rfl) q130 :); have q135 := (fun
                                                   (q115 : ¬Tropic.Promo q4 false q19 q20) => have q132 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q22 17 q20 19 rfl rfl) q115 :); have q133 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) q131 (Tropic.Pack.spot (Nat.pow 19 17)) q132 :); (Tropic.Lin.finish q4 q22 true q19 true (Tropic.Pack.spot (Nat.pow 19 16))
                                                   (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.spot (Nat.pow 19 16)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.spot (Nat.pow 19 17))))
                                                   (Tropic.Lin.plus _ _ _ _ _ q116 _ q133) 0 (@Tropic.checked q4 q22 _ 19 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q74) :) :); have q136 := (Tropic.Step.promo_cmp _ _ _ _
                                                   (Classical.byContradiction q135) :); have q138 := (Tropic.Mag.plus _ _ _ _ q137 _ (@Tropic.Mag.plus q4 q22 _ _ (@Tropic.Mag.weak q4 q22 _ q28 q5 _
                                                   (Tropic.spot_intro q4 q22 2 q5 19 rfl rfl) q19 _ (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q74) (Tropic.Step.cmp_z _ _ _ _ q50)
                                                   (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q22 _ q28 q19 _ (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) q20 _ (Tropic.spot_intro q4 q22 17 q20 19 rfl rfl) q136 q75
                                                   (@Tropic.Mag.twoMark q4 _))) :); have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 17 q20 19 rfl rfl) _ _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) q114
                                                   (Tropic.Step.cmp_link _ q28 _ _ q136 q75) _ q138 (@Tropic.checked q4 q22 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q139 :) :); have q142 := (Tropic.Step.cmp_link _ q28 _ _
                                                   (Tropic.Step.promo_cmp _ _ _ _ q71) q141 :); have q143 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) _ _
                                                   (Tropic.spot_intro q4 q22 2 q5 19 rfl rfl) q140 q142 _ (@Tropic.Mag.plus q4 q22 q28 _ (@Tropic.Mag.weak q4 q22 q28 q28 q5 _ (Tropic.spot_intro q4 q22 2 q5 19 rfl rfl) q15 _
                                                   (Tropic.spot_intro q4 q22 9 q15 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q60) (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.rootMark q4 q28)) _ (@Tropic.Mag.weak q4 q22 q28 q28 q15 _
                                                   (Tropic.spot_intro q4 q22 9 q15 19 rfl rfl) q19 _ (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q71) q141 (Tropic.Mag.rootMark q4 q28)))
                                                   (@Tropic.checked q4 q22 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q143 :) :); have q145 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) q144 :);
                                                   have q146 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q70) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))) q145 :); have q154 := (fun (q69 : ¬Tropic.Cmp q4 q28 q15
                                                   (Tropic.Op.sub q4 |q19| q19)) => have q151 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q4 q22 18 _ 19 rfl rfl) q69 :); have q152 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 18))) q151 (Tropic.Pack.spot (Nat.pow 19 20)) q150 :); (Tropic.Lin.finish q4 q22 true q15 true (Tropic.Pack.spot (Nat.pow 19 9))
                                                   (Tropic.spot_intro q4 q22 9 q15 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 18)) (Tropic.Pack.spot
                                                   (Nat.pow 19 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 20)) (Tropic.Pack.spot
                                                   (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 19)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 19 18))) (Tropic.Pack.spot (Nat.pow 19 20)))) (Tropic.Lin.plus _ _ _ _ _ q146 _ q152) 0 (@Tropic.checked q4 q22 _ 19 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q60) :) :);
                                                   have q155 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q154) q141 :); have q156 := (Tropic.Step.of_zero _ (Tropic.Op.sub q4 |q19| q21) true
                                                   (Tropic.Op.maxComp q4 q19 q21 q155) :); have q157 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q4 q22 23 _ 19 rfl rfl) q156 :); have q158 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 23))) q157 (Tropic.Pack.spot (Nat.pow 19 20)) q150 :); have q161 := (fun (q62 : ¬Tropic.Promo q4 false q15 q19) =>
                                                   have q68 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) q62 :); have q159 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 16)) q68 _ q158 :);
                                                   (Tropic.Lin.finish q4 q22 true q15 true (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q4 q22 9 q15 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 21)) (Tropic.Pack.spot (Nat.pow 19 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 22))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 23)) (Tropic.Pack.spot (Nat.pow 19 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 19)))) (Tropic.Pack.swap
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 20)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 19))))))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 19 22)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 16)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 23))) (Tropic.Pack.spot
                                                   (Nat.pow 19 20))))) (Tropic.Lin.plus _ _ _ _ _ q67 _ q159) 0 (@Tropic.checked q4 q22 _ 19 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q60) :) :); have q162 := (Tropic.Step.promo_cmp _ _ _ _
                                                   (Classical.byContradiction q161) :); have q163 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) _ _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) (@Scale.R.mod G
                                                   (Scale.res G a)) (Tropic.Step.cmp_link _ q28 _ _ q162 q141) (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q170 := (fun (q168 : ¬Tropic.Cmp q4 q28 q5 q19) => Tropic.Mag.finish _ _
                                                   (@Tropic.Mag.forceOut q4 q22 q28 q28 q19 _ (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) q5 _ (Tropic.spot_intro q4 q22 2 q5 19 rfl rfl) q168 (Tropic.Step.cmp_link _ q28 _ _ q162 q141) _
                                                   (@Tropic.Mag.plus q4 q22 q28 _ (@Tropic.Mag.weak q4 q22 q28 q28 q5 _ (Tropic.spot_intro q4 q22 2 q5 19 rfl rfl) q15 _ (Tropic.spot_intro q4 q22 9 q15 19 rfl rfl)
                                                   (Tropic.Step.promo_cmp _ _ _ _ q60) (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.rootMark q4 q28)) _ (@Tropic.Mag.weak q4 q22 q28 q28 q15 _ (Tropic.spot_intro q4 q22 9 q15 19 rfl rfl) q19 _
                                                   (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) q162 q141 (Tropic.Mag.rootMark q4 q28))) (@Tropic.checked q4 q22 _ 19 rfl rfl)) :); have q171 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q4 q22 2 q5 19 rfl rfl) _ _ (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) (Classical.byContradiction q170) (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.rootMark q4 q28) :);
                                                   have q182 := (fun (q164 : Tropic.Cmp q4 q28 q19 a) => have q165 := (Tropic.Step.cmp_link _ _ _ _ q164 (Tropic.Step.cmp_link _ q28 _ _ q162 q141) :);
                                                   have q172 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) _ _ (Tropic.spot_intro q4 q22 12 a 19 rfl rfl) q164 (Tropic.Step.cmp_link _ q28 _ _ q162 q141)
                                                   (Tropic.Mag.rootMark q4 q28) :); have q175 := (fun (q166 : Tropic.Cmp q4 q28 q17 q6) => have q167 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 12 a 19 rfl rfl) _ _
                                                   (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) ma q165 (@Tropic.Mag.forceMark q4 q22 q28 _ _ (Tropic.spot_intro q4 q22 10 q17 19 rfl rfl) _ (@Tropic.Mag.plus q4 q22 q28 _ q82 _
                                                   (@Tropic.Mag.weak q4 q22 q28 q28 q17 _ (Tropic.spot_intro q4 q22 10 q17 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) q166 q85 (Tropic.Mag.rootMark q4 q28)))
                                                   (@Tropic.checked q4 q22 _ 19 rfl rfl)) :); have q173 := (Tropic.Mag.plus _ _ _ _ q167 _ (Tropic.Mag.plus _ _ _ _ q171 _ q172) :); have q174 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) _ _ (Tropic.spot_intro q4 q22 2 q5 19 rfl rfl) q90 q12 _ q173 q91 :); (Tropic.Mag.finish _ _ q174 :) :);
                                                   have q176 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q4 q22 10 q17 19 rfl rfl) _ _ q80 (Tropic.Step.cost_ub _ _ q175) q85 (Tropic.Mag.twoMark q4 q8) :);
                                                   have q177 := (Tropic.Mag.plus _ _ _ _ q79 _ (Tropic.Mag.plus _ _ _ _ q176 _ q103) :); have q178 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q22 10 q17 19 rfl rfl) _ q177
                                                   (@Tropic.checked q4 q22 _ 19 rfl rfl) :); have q179 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 12 a 19 rfl rfl) _ _
                                                   (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) ma q165 q178 :); have q180 := (Tropic.Mag.plus _ _ _ _ q179 _ (@Tropic.Mag.plus q4 q22 q8 _ (@Tropic.Mag.weak q4 q22 q8 q28 q5 _
                                                   (Tropic.spot_intro q4 q22 2 q5 19 rfl rfl) q19 _ (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) (Classical.byContradiction q170) (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.twoMark q4 q8)) _
                                                   (@Tropic.Mag.weak q4 q22 q8 q28 q19 _ (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) a _ (Tropic.spot_intro q4 q22 12 a 19 rfl rfl) q164 (Tropic.Step.cmp_link _ q28 _ _ q162 q141)
                                                   (Tropic.Mag.twoMark q4 q8))) :); have q181 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) _ _
                                                   (Tropic.spot_intro q4 q22 2 q5 19 rfl rfl) q50 q12 _ q180 q91 :); (Tropic.Mag.finish _ _ q181 :) :); have q185 := (fun (q61 : ¬Tropic.Cmp q4 (Scale.v G) a q6) =>
                                                   have q183 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q4 q22 12 a 19 rfl rfl) _ _ (Tropic.spot_intro q4 q22 16 q19 19 rfl rfl) q182 (Tropic.Step.cmp_z _ _ _ _ q61) :);
                                                   have q184 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) _ _ (Tropic.spot_intro q4 q22 12 a 19 rfl rfl) q61 q12 _ (Tropic.Mag.plus _ _ _ _ q163 _ q183)
                                                   (@Tropic.checked q4 q22 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q184 :) :); have q186 := (Tropic.Op.impApp _ _ (@Scale.res_approx G a) (Classical.byContradiction q185) :);
                                                   have q187 := (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q6 q20) (@Iff.refl _) q186 :); have q193 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 22))) q66
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 23))) q157 :); have q208 := (fun (q194 : Tropic.Promo q4 false q15 a) => have q195 := (Tropic.Step.cmp_link _ q28 _ _
                                                   (Tropic.Step.promo_cmp _ _ _ _ q194) q141 :); have q205 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 12 a 19 rfl rfl) _ _
                                                   (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) ma q195 q204 :); have q206 := (Tropic.Mag.plus _ _ _ _ q205 _ (@Tropic.Mag.plus q4 q22 q8 _ (@Tropic.Mag.weak q4 q22 q8 q28 q5 _
                                                   (Tropic.spot_intro q4 q22 2 q5 19 rfl rfl) q15 _ (Tropic.spot_intro q4 q22 9 q15 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q60) (Tropic.Step.cmp_z _ _ _ _ q50)
                                                   (Tropic.Mag.twoMark q4 q8)) _ (@Tropic.Mag.weak q4 q22 q8 q28 q15 _ (Tropic.spot_intro q4 q22 9 q15 19 rfl rfl) a _ (Tropic.spot_intro q4 q22 12 a 19 rfl rfl)
                                                   (Tropic.Step.promo_cmp _ _ _ _ q194) q141 (Tropic.Mag.twoMark q4 q8))) :); have q207 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) _ _
                                                   (Tropic.spot_intro q4 q22 2 q5 19 rfl rfl) q50 q12 _ q206 (@Tropic.checked q4 q22 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q207 :) :); have q209 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                   (Tropic.spot_intro q4 q22 12 a 19 rfl rfl) q208 :); have q215 := (fun (q188 : ¬Tropic.Promo q4 true q15 q20) => have q210 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                   (Tropic.spot_intro q4 q22 17 q20 19 rfl rfl) q188 :); have q211 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 12)) q209 (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 19 17))) q210 :); have q212 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 20)) q150 _ q211 :); have q213 := (Tropic.Lin.plus _ _ _ _ _
                                                   (Tropic.Lin.plus _ _ _ _ _ q192 _ q193) _ q212 :); (Tropic.Lin.finish q4 q22 true q15 true (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q4 q22 9 q15 19 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 21)) (Tropic.Pack.spot (Nat.pow 19 16)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 23)) (Tropic.Pack.spot (Nat.pow 19 21))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 19 19))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 20)) (Tropic.Pack.spot (Nat.pow 19 9)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.spot (Nat.pow 19 16))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 19 12)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 23))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 19 20)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 17)))))) q213 0 (@Tropic.checked q4 q22 _ 19 rfl rfl)
                                                   (Tropic.Step.promo_sign _ _ _ _ q60) :) :); have q216 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q215) :); have q217 := (Tropic.Mag.plus _ _ _ _ q137 _
                                                   (@Tropic.Mag.plus q4 q22 _ _ (@Tropic.Mag.weak q4 q22 _ q28 q5 _ (Tropic.spot_intro q4 q22 2 q5 19 rfl rfl) q15 _ (Tropic.spot_intro q4 q22 9 q15 19 rfl rfl)
                                                   (Tropic.Step.promo_cmp _ _ _ _ q60) (Tropic.Step.cmp_z _ _ _ _ q50) (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q22 _ q28 q15 _ (Tropic.spot_intro q4 q22 9 q15 19 rfl rfl) q20 _
                                                   (Tropic.spot_intro q4 q22 17 q20 19 rfl rfl) q216 q141 (@Tropic.Mag.twoMark q4 _))) :); have q218 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 17 q20 19 rfl rfl) _ _
                                                   (Tropic.spot_intro q4 q22 1 q6 19 rfl rfl) q187 (Tropic.Step.cmp_link _ q28 _ _ q216 q141) _ q217 (@Tropic.checked q4 q22 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q218 :) :);
                                                   have q220 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q22 9 q15 19 rfl rfl) q219 :); have q225 := (fun (q59 : ¬Tropic.Promo q4 true q5 (certRadius - q15)) =>
                                                   have q222 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q220 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))
                                                   (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q221 q59) :); have q223 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q22 _ q5 _ (@Tropic.Lin.radd q4 q22 _ _
                                                   (@Tropic.spot_intro q4 q22 0 _ 19 rfl rfl) q15 _ (@Tropic.spot_intro q4 q22 9 q15 19 rfl rfl) q5 _ (Tropic.spot_intro q4 q22 2 q5 19 rfl rfl) (@Tropic.Op.subRow q4 q5 q15))) _ q222 :);
                                                   (Tropic.Lin.finish q4 q22 true q5 true (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q4 q22 2 q5 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) q223 0 (@Tropic.checked q4 q22 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q9 q5) (@And.left _ _ (@Q_large _))) :) :);
                                                   have q226 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q225) :); have q227 := (Tropic.Step.cmp_link _ q28 _ _ q226 (Tropic.Step.cmp_z _ _ _ _ q50) :);
                                                   have q228 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) q58 q227 _ (@Tropic.Mag.plus q4 q22 _ _ q137 _
                                                   (@Tropic.Mag.weak q4 q22 _ q28 q5 _ (Tropic.spot_intro q4 q22 2 q5 19 rfl rfl) _ _ q221 q226 (Tropic.Step.cmp_z _ _ _ _ q50) (@Tropic.Mag.twoMark q4 _)))
                                                   (@Tropic.checked q4 q22 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q228 :)
                                                 exact Classical.byContradiction q229)) m off
  have p := h off (find a) 1 (round v) (round w) (.inl ⟨rfl,rfl⟩)
  simp only [hear,report,relay_id,↓reduceIte] at p t
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   have q2 := @instHFiniteArr _ _ (Concert.finite qi1) (@instHFiniteFixedOfFinite _ Bool.instFinite)
   have q3 := @instHFiniteProdObj _ _ q2 (@instHFiniteFixedOfFinite _ Bool.instFinite)
   have q4 := @instHFiniteArr _ _ (instHFiniteHFin lanes) q3
   have q5 := @lane_nonempty qi1.I lanes
   let q6 := Scale.R.val ((ravg fun l => Flag.tail (X (round v) l) (X (round w) l) (Scale.res G a) ^ 2) / dim V)
   let q7 := Normal.htail (sigma v w) a ^ 2
   have q8 := @Nat.le_of_ble_eq_true (Nat.succ 502900000) 503000000 rfl
   have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
   let q11 := Tropic.Step.one q10
   have q12 := @Iff.mp _ (¬Tropic.Cmp q10 (Q 502900000) (Q 503000000) q11) (@Iff.refl _) (Q_gap q8)
   have q13 := Tropic.Step.cmp_link q10 (Scale.v accuracy) (Q 503000000) q11 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12)
   let q14 := Tropic.Step.cost q10 (Scale.v precision)
   let q15 := q6 - q7
   let q16 := ideal off (find a) (round v) (round w)
   have q17 := @report._proof_1 qi1
   have q18 := @report._proof_2 qi1
   have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q20 : (Tropic.Basis q10) := { base := 17, env := Tropic.fork q10 6 (Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q14) (Tropic.fork q10 1 (fun h => q11) fun h => Scale.v precision)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h =>
                                       Q 503000000) fun h => q6 - Scale.R.val ((ravg fun l => Flag.tail (X (round v) l) (X (round w) l) (sound G (find a)) ^ 2) / dim V)) (Tropic.fork q10 5 (fun h => q15) fun h => q7))) (Tropic.fork q10 9
     (Tropic.fork q10 7 (fun h => q6) (Tropic.fork q10 8 (fun h => q16 - q7) fun h => q16)) (Tropic.fork q10 11 (Tropic.fork q10 10 (fun h => Scale.R.val ((ravg fun l => Flag.tail (X (round v) l) (X (round w) l) (sound G
     (find a)) ^ 2) / dim V) - q16) fun h => Scale.R.val ((ravg fun l => Flag.tail (X (round v) l) (X (round w) l) (sound G (find a)) ^ 2) / dim V)) (Tropic.fork q10 12 (fun h => 2) fun h => Tropic.Op.sub q10 2 (Scale.v precision)))) }
   have q21 := Tropic.spot_intro q10 q20 3 (Q 503000000) 17 rfl rfl
   have q22 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Q 502900000) (Scale.v accuracy))
   have q23 := Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q10 q20 1 q11 17 rfl rfl) (And.right (QS_cmp 503000000)) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.rightMark _ _ _ _ q22)
   have q24 := Tropic.checked q10 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 3))))) 17 rfl rfl
   have q25 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q20 1 q11 17 rfl rfl) _ _ q21 q12 q13 _ q23 q24
   let q27 := Tropic.Step.two q10
   have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q20 5 q15 17 rfl rfl) _ _ (Tropic.spot_intro q10 q20 6 q7 17 rfl rfl) _ _ (Tropic.spot_intro q10 q20 7 q6 17 rfl rfl) (Tropic.Op.subRow q10 q6 q7)
   have q29 := Tropic.Lin.rzPlus _ _ _ q28 _ (@Tropic.Lin.rzNeg q10 q20 _ (@Tropic.Lin.radd q10 q20 _ _ (@Tropic.spot_intro q10 q20 8 _ 17 rfl rfl) q7 _ (Tropic.spot_intro q10 q20 6 q7 17 rfl rfl) q16 _
     (@Tropic.spot_intro q10 q20 9 q16 17 rfl rfl) (@Tropic.Op.subRow q10 q16 q7)))
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q20 _ (@Tropic.Lin.radd q10 q20 _ _ (@Tropic.spot_intro q10 q20 10 _ 17 rfl rfl) q16 _ (@Tropic.spot_intro q10 q20 9 q16 17 rfl rfl) _ _
     (@Tropic.spot_intro q10 q20 11 _ 17 rfl rfl) (@Tropic.Op.subRow q10 _ q16))) _ (@Tropic.Lin.rzNeg q10 q20 _ (@Tropic.Lin.radd q10 q20 _ _ (@Tropic.spot_intro q10 q20 4 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q10 q20 11 _ 17 rfl rfl) q6 _
     (Tropic.spot_intro q10 q20 7 q6 17 rfl rfl) (@Tropic.Op.subRow q10 q6 _)))
   have q31 := Tropic.Lin.ofZero _ _ false q15 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q30)
   have q49 := Tropic.spot_intro q10 q20 2 (Scale.v precision) 17 rfl rfl
   have q51 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q20 1 q11 17 rfl rfl)
   have q52 := Tropic.Mag.ofUnit _ _ (Scale.v accuracy) _ (Tropic.Mag.negUnit _ _ _ q51)
   have q55 := fun (q53 : Tropic.Good q10 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q53)
   have q62 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 (Q 502900000) (Scale.v accuracy))
   have q65 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzPlus q10 q20 _ (@Tropic.Lin.rscale q10 q20 _ _ (@Tropic.spot_intro q10 q20 12 _ 17 rfl rfl) q11 _ (Tropic.spot_intro q10 q20 1 q11 17 rfl rfl) 1 2 (@Tropic.Op.castRow q10 2)) _
     (@Tropic.Lin.radd q10 q20 _ _ (@Tropic.spot_intro q10 q20 13 _ 17 rfl rfl) _ _ q49 _ _ (@Tropic.spot_intro q10 q20 12 _ 17 rfl rfl) (@Tropic.Op.subRow q10 _ _)))
   have q66 := Tropic.spot_intro q10 q20 13 (Tropic.Op.sub q10 2 (Scale.v precision)) 17 rfl rfl
   have q67 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 2 (Scale.v precision))) (Tropic.Op.leSub q10 2 (Scale.v precision)) (Scale.two_le (QS 502900000))
   have q70 := fun (q64 : ¬Tropic.Promo q10 true q11 (Scale.v precision)) => have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q49 q64) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 13))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q66 q67) :); (Tropic.Lin.finish q10 q20 true q11 true (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q10 q20 1 q11 17 rfl rfl) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                            (Nat.pow 17 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 13)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 17 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 17 13))))) (Tropic.Lin.plus _ _ _ _ _ q65 _ q68) 1 (@Tropic.checked q10 q20 _ 17 rfl rfl) (Tropic.Step.pos_one q10) :)
   have q71 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q70)
   have q72 := Tropic.Mag.weak _ _ _ _ _ _ q49 _ _ (Tropic.spot_intro q10 q20 1 q11 17 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q27 _ _ q71 q13) (@Tropic.Mag.leftMark q10 _ _ _ q22)
   have q79 := fun (q1 : ¬AlmostEq (Scale.v precision) q6 q7) => have q34 := (fun (q33 : ¬Tropic.Cmp q10 (Scale.v precision) q11 q15) => q1 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q35 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q34) q13 :); have q37 := (fun (q32 : Tropic.Cmp q10 q27 q15 (q16 - q7)) => have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 q20 8 _ 17 rfl rfl) _ _
     (Tropic.spot_intro q10 q20 1 q11 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@ideal_law qi1 v w a mv mw ma)) (Tropic.Step.cmp_link _ _ _ _ q32 q35) _ (@Tropic.Mag.plus q10 q20 _ _ (@Tropic.Mag.weak q10 q20 _ _ q11 _
     (Tropic.spot_intro q10 q20 1 q11 17 rfl rfl) q15 _ (Tropic.spot_intro q10 q20 5 q15 17 rfl rfl) (Classical.byContradiction q34) q13 (@Tropic.Mag.rootMark q10 _)) _ (@Tropic.Mag.weak q10 q20 _ q27 q15 _
     (Tropic.spot_intro q10 q20 5 q15 17 rfl rfl) _ _ (@Tropic.spot_intro q10 q20 8 _ 17 rfl rfl) q32 q35 (@Tropic.Mag.twoMark q10 _))) (@Tropic.checked q10 q20 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q36 :) :);
     have q38 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q10 q20 8 _ 17 rfl rfl) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ q31 (Tropic.Pack.spot (Nat.pow 17 8)) q38 :); have q42 := (fun
     (q40 : Tropic.Cmp q10 q27 q15 (Scale.R.val ((ravg fun l => Flag.tail (X (round v) l) (X (round w) l) (sound G (find a)) ^ 2) / dim V) - q16)) => have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q10 q20 10 _ 17 rfl rfl) _ _ (Tropic.spot_intro q10 q20 1 q11 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) p) (@Tropic.Step.cmp_link q10 q27 q15 _ q40 q35) _ (@Tropic.Mag.plus q10 q20 _ _
     (@Tropic.Mag.weak q10 q20 _ _ q11 _ (Tropic.spot_intro q10 q20 1 q11 17 rfl rfl) q15 _ (Tropic.spot_intro q10 q20 5 q15 17 rfl rfl) (Classical.byContradiction q34) q13 (@Tropic.Mag.rootMark q10 _)) _
     (@Tropic.Mag.weak q10 q20 _ q27 q15 _ (Tropic.spot_intro q10 q20 5 q15 17 rfl rfl) _ _ (@Tropic.spot_intro q10 q20 10 _ 17 rfl rfl) q40 q35 (@Tropic.Mag.twoMark q10 _))) (@Tropic.checked q10 q20 _ 17 rfl rfl) :);
     (Tropic.Mag.finish _ _ q41 :) :); have q43 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q10 q20 10 _ 17 rfl rfl) q42 :); have q47 := (fun (q26 : ¬Tropic.Cmp q10 q27 q15 (q6 - Scale.R.val ((ravg fun l => Flag.tail (X
     (round v) l) (X (round w) l) (sound G (find a)) ^ 2) / dim V))) => have q44 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q10 q20 4 _ 17 rfl rfl) q26 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 17 10)) q43 (Tropic.Pack.spot (Nat.pow 17 4)) q44 :); (Tropic.Lin.finish q10 q20 false q15 false (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q10 q20 5 q15 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 11)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))))) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q45) 0
     (@Tropic.checked q10 q20 _ 17 rfl rfl) q35 :) :); have q48 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q35 :); have q61 := (fun (q50 : Tropic.Cmp q10 q27 q14 q11) => have q56 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q10 q20 0 q14 17 rfl rfl) _ _ (Tropic.spot_intro q10 q20 1 q11 17 rfl rfl) q50 q55 (Tropic.Mag.twoMark q10 (Scale.v accuracy)) :); have q57 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q10 q20 0 q14 17 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q52 _ q56) (@Tropic.checked q10 q20 _ 17 rfl rfl) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q20 1 q11 17 rfl rfl) _ _
     (Tropic.spot_intro q10 q20 5 q15 17 rfl rfl) (Classical.byContradiction q34) q13 q57 :); have q59 := (Tropic.Mag.plus _ _ _ _ q58 _ (@Tropic.Mag.weak q10 q20 _ q27 q15 _ (Tropic.spot_intro q10 q20 5 q15 17 rfl rfl) _ _
     (@Tropic.spot_intro q10 q20 4 _ 17 rfl rfl) (Classical.byContradiction q47) q35 (Tropic.Mag.twoMark q10 (Scale.v accuracy))) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 q20 4 _ 17 rfl rfl) _ _
     (Tropic.spot_intro q10 q20 1 q11 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) t) q48 _ q59 (@Tropic.checked q10 q20 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :); have q63 := (Tropic.Mag.weak _ _ _ q27 _ _
     (Tropic.spot_intro q10 q20 0 q14 17 rfl rfl) _ _ q49 (Tropic.Step.cost_ub _ _ q61) q55 q62 :); have q73 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q20 _ _ (@Tropic.Mag.negUnit q10 q20 _ (@Tropic.Mag.ofOne q10 q20 _
     (Tropic.spot_intro q10 q20 1 q11 17 rfl rfl)))) _ (Tropic.Mag.plus _ _ _ _ q63 _ q72) :); have q74 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q20 0 q14 17 rfl rfl) _ q73 (@Tropic.checked q10 q20 _ 17 rfl rfl) :);
     have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q20 1 q11 17 rfl rfl) _ _ (Tropic.spot_intro q10 q20 5 q15 17 rfl rfl) (Classical.byContradiction q34) q13 q74 :); have q76 := (Tropic.Mag.plus _ _ _ _ q75 _
     (@Tropic.Mag.weak q10 q20 _ q27 q15 _ (Tropic.spot_intro q10 q20 5 q15 17 rfl rfl) _ _ (@Tropic.spot_intro q10 q20 4 _ 17 rfl rfl) (Classical.byContradiction q47) q35 q62) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q10 q20 4 _ 17 rfl rfl) _ _ (Tropic.spot_intro q10 q20 1 q11 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) t) q48 _ q76 (@Tropic.checked q10 q20 _ 17 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q25 q77) :)
   exact Classical.byContradiction q79)

/-- Upgrade from key grid. -/
def toBook (h : Plays X) (lx : Legal X)
    (zero : ∀ l, X (round (tempZero p.I)) l = 0)
    (box : ∀ v l, (X v l).box certRadius)
    (pos : 0 < V.dim) : p.Book V where
  flag v := X (round v)
  legal := by exact fun I => plot_fun fun J r x a => Plot.app (lx J) (plot_opack (legal_auto p.I J) (legal_auto Key J) (plot_fun fun J_1 r x_1 a => Transfer.Prog.plot_read ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℝ) × ℝ) × ℝ)
    (fun ρ => Fin (ρ.1.1.1.1.2 * ρ.1.1.1.2 + ρ.1.1.1.1.2 * ρ.1.1.1.2 + 1)) (fun ρ => ⟨min (ρ.1.1.1.1.2 * ρ.1.1.1.2 + ρ.1.1.1.1.2 * ρ.1.1.1.2) ⌊(ρ.1.1.2 + ρ.1.2) / ρ.2⁻¹⌋₊, find._proof_1 ρ⟩) (Transfer.Prog.plot_push
    ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℝ) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℝ) (legal_auto
    (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 502950000)) (QN 508500000)) J_1) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_1)
    (legal_auto p.I J_1)) (legal_auto (fixed ℝ) J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (legal_auto (Q 502950000) J_1)) (legal_auto (Q 508500000) J_1))))
  zero := zero
  box _ l := box _ l
  law := h.law lx box pos
  cov {v} _ g := h.keep (.inr ⟨off_ne,.inl ⟨g,rfl,spin_eq ..⟩⟩)
  keep_pos s g want k := h.keep (.inr ⟨off_ne,
    .inr ⟨want,rfl,s,.inl ⟨play_indicator s (.inl rfl),k⟩⟩⟩)
  keep_neg s g want k := h.keep (.inr ⟨off_ne,
    .inr ⟨want,rfl,s,.inr ⟨play_indicator s (.inr rfl),k⟩⟩⟩)

variable {k' : HX.Sig receipt} {C' : HX receipt k'} {W : C'.Obj}
variable {u : Note p → V.Sub} {y : Note p → W.Sub}

theorem forward_grain (lu : Legal u) (h : Forwards (emit u) y) (v l) :
    Grained (fun a => y (choose v l a)) (grid receipt) where
  le r := h.mono (by rw [key_emit lu,key_emit lu]; exact (decode_grid lu v l).le r)
  full r := h.top (by rw [key_emit lu]; exact (decode_grid lu v l).full r)
  empty r := h.bot (by rw [key_emit lu]; exact (decode_grid lu v l).empty r)

/-- Full book in recipient guaranteed on transfer of emits. -/
theorem read (lu : Legal u) (pos : 0 < V.dim)
    (cost : fine (decode u) ≤ V.dim / 100)
    (ly : Legal y) (unit : W.dim = 1)
    (h : Forwards (emit u) y) :
    ∃ (book : p.Book W) (sel : Temp p.I → Track p → ℝˢ → Note p),
      Legal sel ∧ ∀ v l a, y (sel v l a) = (book.flag v l).cut a := by
  let Y : Sheet p W := fun v l => Flag.make (l := by exact fun I => plot_fun fun J r x a => Plot.app (ly J) (Plot.app (Plot.app (Plot.app (legal_choose J) (legal_auto v J)) (legal_auto l J)) ‹Plot x›)) _ _ (forward_grain lu h v l)
  have hy : Legal Y := by unfold Y; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_make J_1) (legal_auto W J_1)) (legal_auto (grid receipt) J_1)) (plot_fun
                            fun J_2 r_1 x_2 a => Plot.app (ly J_2) (Plot.app (Plot.app (Plot.app (legal_choose J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
                            (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›))) (plot_proof fun i => forward_grain lu h (x (ieval r i)) (x_1 i))) (plot_proof
    fun i I => plot_fun fun J_2 r_1 x_2 a => Plot.app (ly J_2) (Plot.app (Plot.app (Plot.app (legal_choose J_2) (legal_auto (x (ieval r i)) J_2)) (legal_auto (x_1 i) J_2)) ‹Plot x_2›))
  have grain (v l) : (Y v l).On (grid receipt) := Flag.make_on ..
  have matchLen (v l w m a b) :
      (both (decode u v l) (decode u w m) a b).val =ₐ[receipt.v]
        (both (Y v l) (Y w m) a b).val := by
    rw [both, ← key_emit lu, ← key_emit lu]
    exact (h.dim _ _).symm
  have plays : Plays Y := by
    intro b a g v w ok
    have r := cross_report (decode_grid lu) grain (by exact fun I => Plot.app (Plot.app (legal_decode I) (legal_auto V I)) (lu I)) hy matchLen b a g v w
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := Scale.v precision
     let q3 := Scale.R.val (report Y b a g v w / dim W)
     let q4 := ideal b a v w
     have q5 := @Nat.le_of_ble_eq_true (Nat.succ 502900000) 503000000 rfl
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Q 503000000
     let q9 := Tropic.Step.one q7
     have q10 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 502900000) q8 q9) (@Iff.refl _) (Q_gap q5)
     have q11 := Tropic.Step.cmp_link q7 (Scale.v accuracy) q8 q9 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
     let q12 := Q 509999999
     let q13 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Q 502900000) q8) q12) (Scale.v receipt)
     have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q13)
     have q15 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
     let q16 := Tropic.Step.cost q7 q2
     let q17 := Slack 600000000
     let q18 := Scale.R.val (report (decode u) b a g v w / dim V)
     let q19 := q3 - q4
     let q20 := q18 - q4
     have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q22 := Tropic.Op.sub q7 2 q2
     let q23 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q16) fun h => q9) (Tropic.fork q7 2 (fun h => q2) fun h => q8)) (Tropic.fork q7 5 (Tropic.fork q7 4
                                        (fun h => Tropic.Step.cost q7 q8) fun h => q12) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q12) fun h => q17))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => q18 - q3) fun h =>
       q19) (Tropic.fork q7 10 (fun h => q4) fun h => q3)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q20) fun h => q18) (Tropic.fork q7 14 (fun h => 2) fun h => q22))) }
     have q24 := Tropic.spot_intro q7 q23 4 (Tropic.Step.cost q7 q8) 13 rfl rfl
     have q25 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q24 q15) _ (@Tropic.Mag.weak q7 q23 q13 _ q8 _ (@Tropic.spot_intro q7 q23 3 q8 13 rfl rfl) _ _ q24 (@Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q10)
       (@Tropic.Mag.twoMark q7 q13))
     have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 1 q9 13 rfl rfl))) _ q25
     have q27 := Tropic.checked q7 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))) 13 rfl rfl
     have q28 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 1 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 3 q8 13 rfl rfl) q10 q11 _ q26 q27
     have q29 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q23 1 q9 13 rfl rfl)
     have q30 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q23 6 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 q13 _ q12 q14)
     have q31 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 509999999 rfl
     have q32 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q12 q9) (@Iff.refl _) (Q_gap q31)
     have q33 := Tropic.spot_intro q7 q23 6 (Tropic.Step.cost q7 q12) 13 rfl rfl
     let q34 := Tropic.Step.two q7
     have q35 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q23 5 q12 13 rfl rfl) _ _ q33 (Tropic.Step.cost_lb q7 q12) (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.twoMark q7 q13)
     have q36 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q29) _ (Tropic.Mag.plus _ _ _ _ q30 _ q35)
     have q37 := Tropic.checked q7 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))))) 13 rfl rfl
     have q38 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 1 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 5 q12 13 rfl rfl) q32 q11 _ q36 q37
     have q39 := @Iff.mp _ (¬Tropic.Cmp q7 q12 q17 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
     have q42 := fun (q40 : Tropic.Good q7 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q7 true true q17) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q17) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q7 q17 true q40)
     have q43 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 7 q17 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 1 q9 13 rfl rfl) (@tall _ instBigReceipt) q42 (@Tropic.Mag.rightMark q7 q13 _ _ (Tropic.Mag.rootMark q7 q13))
     have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 1 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 7 q17 13 rfl rfl) q39 q11 _ q43 (@Tropic.checked q7 q23 _ 13 rfl rfl)
     have q45 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q28 q38) q44
     have q47 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q23 12 q20 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 10 q4 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 13 q18 13 rfl rfl) (Tropic.Op.subRow q7 q18 q4)
     have q48 := Tropic.Lin.rzPlus _ _ _ q47 _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 8 _ 13 rfl rfl) q3 _ (@Tropic.spot_intro q7 q23 11 q3 13 rfl rfl) q18 _
       (Tropic.spot_intro q7 q23 13 q18 13 rfl rfl) (@Tropic.Op.subRow q7 q18 q3)))
     have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 q19 _ (Tropic.spot_intro q7 q23 9 q19 13 rfl rfl) q4 _ (@Tropic.spot_intro q7 q23 10 q4 13 rfl rfl) q3 _
       (@Tropic.spot_intro q7 q23 11 q3 13 rfl rfl) (@Tropic.Op.subRow q7 q3 q4))) _ q48
     have q54 := fun (q51 : Probe) => have q52 := (@legal_auto _ _ _ (@Obj.instAllLegal G k C) V q51 :); (Plot.app (Plot.app (@legal_decode p _ qi1 k C q51) q52) (lu q51) :)
     have q55 := @plays_of_fine _ _ qi1 _ _ _ _ q54 pos cost _ a _ _ _ ok
     have q56 := @Iff.mp _ (¬Tropic.Cmp q7 q2 q9 q20) (@Iff.refl _) q55
     have q69 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q29)
     have q71 := Tropic.Mag.ofUnit _ _ (Scale.v receipt) _ (Tropic.Mag.negUnit _ _ _ q29)
     have q74 := fun (q72 : Tropic.Good q7 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q72)
     have q83 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q7 q23 _ (@Tropic.Lin.rscale q7 q23 _ _ (@Tropic.spot_intro q7 q23 14 _ 13 rfl rfl) q9 _ (Tropic.spot_intro q7 q23 1 q9 13 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _
       (@Tropic.Lin.radd q7 q23 q22 _ (@Tropic.spot_intro q7 q23 15 q22 13 rfl rfl) q2 _ (Tropic.spot_intro q7 q23 2 q2 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q23 14 _ 13 rfl rfl) (@Tropic.Op.subRow q7 _ q2)))
     have q85 := @Iff.mp _ (Tropic.Good q7 true true q22) (Tropic.Op.leSub q7 2 q2) (Scale.two_le (QS 502900000))
     have q86 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q7 q23 15 q22 13 rfl rfl) q85
     have q89 := fun (q82 : ¬Tropic.Promo q7 true q9 q2) => have q84 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q23 2 q2 13 rfl rfl) q82 :); have q87 := (Tropic.Lin.plus q7 q23 true q9 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 2))) q84 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))) q86 :); (Tropic.Lin.finish q7 q23 true q9 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q7 q23 1 q9 13 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                             (Nat.pow 13 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 15)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 13 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 13 15))))) (Tropic.Lin.plus _ _ _ _ _ q83 _ q87) 1 (@Tropic.checked q7 q23 _ 13 rfl rfl) (Tropic.Step.pos_one q7) :)
     have q90 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q89)
     have q91 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
     have q92 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 2 q2 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 1 q9 13 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q34 _ _ q90 q11) q91
     have q99 := fun (q1 : ¬AlmostEq q2 q3 q4) => have q58 := (fun (q57 : ¬Tropic.Cmp q7 q2 q9 q19) => q1 (@Iff.mpr _ _ (@Iff.refl _) q57) :); have q59 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) q11 :);
       have q61 := (fun (q50 : Tropic.Cmp q7 q34 q19 q20) => have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 12 q20 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 1 q9 13 rfl rfl) q56
       (Tropic.Step.cmp_link _ _ _ _ q50 q59) _ (@Tropic.Mag.plus q7 q23 q2 _ (@Tropic.Mag.weak q7 q23 q2 q2 q9 _ (Tropic.spot_intro q7 q23 1 q9 13 rfl rfl) q19 _ (Tropic.spot_intro q7 q23 9 q19 13 rfl rfl)
       (Classical.byContradiction q58) q11 (@Tropic.Mag.rootMark q7 q2)) _ (@Tropic.Mag.weak q7 q23 q2 q34 q19 _ (Tropic.spot_intro q7 q23 9 q19 13 rfl rfl) q20 _ (Tropic.spot_intro q7 q23 12 q20 13 rfl rfl) q50 q59
       (@Tropic.Mag.twoMark q7 q2))) (@Tropic.checked q7 q23 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :); have q62 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q23 12 q20 13 rfl rfl) q61 :); have q67 := (fun
       (q46 : ¬Tropic.Cmp q7 q34 q19 (q18 - q3)) => have q63 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q7 q23 8 _ 13 rfl rfl) q46 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 12))) q62 (Tropic.Pack.spot (Nat.pow 13 8)) q63 :); have q65 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q19 _ q49) _ q64 :); (Tropic.Lin.finish q7 q23 false q19 true (Tropic.Pack.spot (Nat.pow 13 9))
       (Tropic.spot_intro q7 q23 9 q19 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Pack.spot (Nat.pow 13 10))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 13 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 12)) (Tropic.Pack.spot (Nat.pow 13 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 13))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 13))))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 13 12))) (Tropic.Pack.spot (Nat.pow 13 8)))) q65 0 (@Tropic.checked q7 q23 _ 13 rfl rfl) q59 :) :); have q68 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) q59 :); have q80 := (fun
       (q70 : Tropic.Cmp q7 q34 q16 q9) => have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q16 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 1 q9 13 rfl rfl) q70 q74 (Tropic.Mag.twoMark q7 (Scale.v receipt)) :);
       have q76 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q16 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q71 _ q75) (@Tropic.checked q7 q23 _ 13 rfl rfl) :); have q77 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q7 q23 1 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 9 q19 13 rfl rfl) (Classical.byContradiction q58) q11 q76 :); have q78 := (Tropic.Mag.plus _ _ _ _ q77 _ (@Tropic.Mag.weak q7 q23 _ q34 q19 _
       (Tropic.spot_intro q7 q23 9 q19 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q23 8 _ 13 rfl rfl) (Classical.byContradiction q67) q59 (Tropic.Mag.twoMark q7 (Scale.v receipt))) :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q7 q23 8 _ 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 1 q9 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) r) q68 _ q78 (@Tropic.checked q7 q23 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :) :);
       have q81 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q23 0 q16 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 2 q2 13 rfl rfl) (Tropic.Step.cost_ub _ _ q80) q74 (Tropic.Mag.twoMark q7 q13) :);
       have q93 := (Tropic.Mag.plus _ _ _ _ q69 _ (Tropic.Mag.plus _ _ _ _ q81 _ q92) :); have q94 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q16 13 rfl rfl) _ q93 (@Tropic.checked q7 q23 _ 13 rfl rfl) :);
       have q95 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 1 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 9 q19 13 rfl rfl) (Classical.byContradiction q58) q11 q94 :); have q96 := (Tropic.Mag.plus _ _ _ _ q95 _
       (@Tropic.Mag.weak q7 q23 q13 q34 q19 _ (Tropic.spot_intro q7 q23 9 q19 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q23 8 _ 13 rfl rfl) (Classical.byContradiction q67) q59 (Tropic.Mag.twoMark q7 q13)) :);
       have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q23 8 _ 13 rfl rfl) _ _ (Tropic.spot_intro q7 q23 1 q9 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) r) q68 _ q96 (@Tropic.checked q7 q23 _ 13 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q45 q97) :)
     exact Classical.byContradiction q99)
  refine ⟨toBook plays hy ?_ ?_ (by rw [unit]; exact zero_lt_one),
    (fun v => choose (round v)), by exact fun I => plot_fun fun J r x a => Plot.app (legal_choose J) (plot_opack (legal_auto p.I J) (legal_auto Key J) (plot_fun fun J_1 r x_1 a => Transfer.Prog.plot_read
                                      ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℝ) × ℝ) × ℝ) (fun ρ => Fin (ρ.1.1.1.1.2 * ρ.1.1.1.2 + ρ.1.1.1.1.2 * ρ.1.1.1.2 + 1)) (fun ρ => ⟨min
                                      (ρ.1.1.1.1.2 * ρ.1.1.1.2 + ρ.1.1.1.1.2 * ρ.1.1.1.2) ⌊(ρ.1.1.2 + ρ.1.2) / ρ.2⁻¹⌋₊, find._proof_1 ρ⟩) (Transfer.Prog.plot_push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℝ) × ℝ) (fun ρ => ℝ)
                                      (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push
                                      ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 502950000)) (QN 508500000)) J_1) (Plot.app (Plot.app (Plot.app (Plot.app
                                      (legal_ieval J_1) (legal_auto p.I J_1)) (legal_auto (fixed ℝ) J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (legal_auto
                                      (Q 502950000) J_1)) (legal_auto (Q 508500000) J_1)))), fun _ _ _ => rfl⟩
  · intro l
    ext1 a; change y _ = _
    rw [Flag.cut_zero]
    split
    · apply h.top; rw [key_emit lu, decode_zero lu play_zero,Flag.cut_zero,if_pos ‹_›]
    · apply h.bot; rw [key_emit lu, decode_zero lu play_zero,Flag.cut_zero,if_neg ‹_›]
  · intro v l; simpa only [mesh.lo, mesh.hi] using (grain v l).within
