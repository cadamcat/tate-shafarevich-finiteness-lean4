-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Flags.Loss
public import OAI.NumberTheory.RankCircuits.Dynamo.Weights

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Dynamo Tally
set_option synthInstance.maxSize 1024

variable {g : Scale} {A : Arena g} {V : A.Obj}

section
variable (w : Weights) (X : Pin → V.Pt) (Y Z : V.Pt)

def fid := w.E (fun i => Y.d (X i)^2) / 2

theorem legal_fid : Legal (@fid _ A) := by unfold fid; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Scale.legal_div_const 2 J_3) (Plot.app (Plot.app
  (Weights.legal_E J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (plot_fun fun J_4 r_3 x_4 a => Plot.app (Scale.legal_pow 2 J_4) (Plot.app
  (Plot.app (Plot.app (Pt.legal_d J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4)))) ‹Plot x_4›))))

theorem fid_nonneg : 0 ≤ fid w X Y := by
  unfold fid; (suffices q0 : ∀ (i : Pin), 0 ≤ Pt.d Y (X i) ^ 2 / 2 from (by
                  set_option backward.isDefEq.respectTransparency false in
                  have q1 := @display_std (Scale.R g) Scale.instFieldR Pin (Weights.E w) (Weights.instSummatorRPinE w)
                  exact @Sums.pointwise _ _ _ _ _ _ false (Weights.instAscendRPinELeFalse w) _ _ _ _ (@Display.probability _ _ _ _ _ _ q1 0 rfl) (@Sums.div _ _ _ _ _ _ _ _ (@Sums.self _ _ _ _ _ _ True.intro)) True.intro q0)); intro; 
                                (set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1
                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 have q3 := @Scale.instIsStrictOrderedRingR g
                                 let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
                                 have q5 := Cash.Proof.preB (Pt.d Y (X qi1)) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
                                 have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q5 rfl
                                 have q7 := @Cash.Rules.div_rule (Scale.R g) q4 (Pt.d Y (X qi1) ^ 2) 2
                                 have q8 := @Cash.Proof.normAtom (Scale.R g) q4 (Pt.d Y (X qi1))
                                 have q9 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q8) q6
                                 have q10 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps) rfl
                                 have q11 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (Scale.R g) q4 2) q10
                                 let q12 := Cash.Proof.pre (Pt.d Y (X qi1)) 2 Cash.Proof.eps
                                 have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q4 q12) rfl
                                 have q14 := Eq.trans q7 (Cash.Proof.normMul _ _ _ _ _ q9 q11 q13)
                                 have q15 := @Cash.Proof.cLeaf (Scale.R g) q4 q12 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                 have q16 := @Cash.Proof.azl (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 1⟩ q12)
                                 have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q4) (Cash.Proof.normNeg _ _ _ q14 q15) q16
                                 have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q12) rfl
                                 have q21 := @Cash.Proof.cLeaf (Scale.R g) q4 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q23 := fun (q1 : ¬0 ≤ Pt.d Y (X qi1) ^ 2 / 2) => have q18 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q17 (@Cash.Proof.negLE _ _ _ _ q1) :); have q20 := (Cash.Proof.hmul _ _ _ _ _ q18
                                   (@Cash.Proof.hpos (Scale.R g) q4 (⟨2, 0, 0⟩) rfl) q19 :); have q22 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hsq _ _ q6) q20 q21 :); (Cash.Proof.hfalse q22 :)
                                 exact Classical.byContradiction q23)

theorem fid_seg {t : g.R} (p : 0 ≤ t) (q : t ≤ 1) :
    fid w X (Y.seg Z t) ≤
      (1-t)*fid w X Y + t*fid w X Z - t*(1-t)*Y.d Z ^ 2/2 := by
  unfold fid; (suffices qqq0 : ∀ (i : Pin), Pt.d (Pt.seg Y Z t) (X i) ^ 2 / 2 ≤ (1 - t) * (Pt.d Y (X i) ^ 2 / 2) + t * (Pt.d Z (X i) ^ 2 / 2) - t * (1 - t) * Pt.d Y Z ^ 2 / 2 from (by
                  set_option backward.isDefEq.respectTransparency false in
                  have qq1 := @Sums.self (Scale.R g) Scale.instFieldR Pin (Weights.E w) (Weights.instSummatorRPinE w) (fun i => Pt.d Y (X i) ^ 2) True.intro
                  have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  have qq3 := @Sums.self (Scale.R g) Scale.instFieldR Pin (Weights.E w) (Weights.instSummatorRPinE w) (fun i => Pt.d Z (X i) ^ 2) True.intro
                  have qq4 := Sums.add _ (Sums.mul_left _ (1 - t) (Sums.div _ 2 qq1)) (Sums.mul_left _ t (Sums.div _ 2 qq3))
                  have qq5 := @display_std (Scale.R g) Scale.instFieldR Pin (Weights.E w) (Weights.instSummatorRPinE w)
                  have qq6 := @Display.probability _ _ _ _ _ _ qq5 (t * (1 - t) * Pt.d Y Z ^ 2 / 2) rfl
                  exact @Sums.pointwise _ _ _ _ _ _ false (Weights.instAscendRPinELeFalse w) _ _ _ _ (@Sums.div _ _ _ _ _ _ _ _ (@Sums.self _ _ _ _ _ _ True.intro)) (Sums.sub _ qq4 qq6) True.intro qqq0))
  intro i; (set_option backward.isDefEq.respectTransparency false in
            let qq2 := Pt.d (Pt.seg Y Z t) (X i)
            have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
            let qq4 := Pt.d Y (X i)
            let qq5 := Pt.d Z (X i)
            have qq6 := @Scale.instIsStrictOrderedRingR g
            let qq7 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := qq6 }
            have qq8 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) qq7 qq4)
            have qq9 := Cash.Proof.preB qq4 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) qq7 Cash.Proof.eps)
            have qq10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq9 rfl
            let qq11 := Cash.Proof.pre qq4 2 Cash.Proof.eps
            have qq12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) qq7 qq11) rfl
            have qq13 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) qq7 qq11)
            have qq14 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq13 rfl
            have qq15 := Cash.Proof.mulL _ _ _ _ _ _ qq12 qq14 (@Cash.Proof.aj _ _ _ _)
            have qq16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub _ _ _ t _ _ _ (@Cash.Proof.normOne _ _) (@Cash.Proof.normNeg _ _ t _ _ (@Cash.Proof.normAtom _ _ t) (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _))
              (Cash.Proof.powDouble _ _ _ _ qq8 qq10) qq15
            have qq17 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) qq7 qq5)
            have qq18 := Cash.Proof.preB qq5 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) qq7 Cash.Proof.eps)
            have qq19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq18 rfl
            let qq20 := Cash.Proof.pre qq5 2 Cash.Proof.eps
            have qq21 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) qq7 qq20)
            have qq22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq21 rfl
            have qq23 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq7 t) (Cash.Proof.powDouble _ _ _ _ qq17 qq19) qq22
            have qq24 := Cash.Proof.normAdd _ _ _ _ _ qq16 qq23 (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
            have qq25 := @Cash.Proof.cLeaf (Scale.R g) qq7 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
            have qq26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq7 t) qq25
            have qq27 := @Cash.Proof.aj (Scale.R g) qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
            have qq28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Scale.R g) qq7) qq26 qq27
            have qq29 := @Cash.Proof.epsR (Scale.R g) qq7 (Cash.Proof.pre t 1 Cash.Proof.eps)
            have qq30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq29 rfl
            have qq31 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) qq7 Cash.Proof.eps)
            have qq32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq31 rfl
            have qq33 := @Cash.Proof.ajs (Scale.R g) qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 2 Cash.Proof.eps))
            have qq34 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq7 t) qq28 (Cash.Proof.mulR _ _ _ _ _ _ qq30 qq32 qq33)
            have qq35 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) qq7 (Pt.d Y Z))
            have qq36 := Cash.Proof.preB (Pt.d Y Z) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) qq7 Cash.Proof.eps)
            have qq37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq36 rfl
            have qq38 := @Cash.Proof.epsL (Scale.R g) qq7 (Cash.Proof.pre (Pt.d Y Z) 2 Cash.Proof.eps)
            have qq39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL t _ _ _ 2 qq38) rfl
            have qq40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 qq38) rfl
            have qq41 := Cash.Proof.mulL _ _ _ _ _ _ qq39 qq40 (@Cash.Proof.aj _ _ _ _)
            have qq42 := Cash.Proof.normMul _ _ _ _ _ qq34 (Cash.Proof.powDouble _ _ _ _ qq35 qq37) qq41
            let qq43 := Cash.Proof.pre t 2 (Cash.Proof.pre (Pt.d Y Z) 2 Cash.Proof.eps)
            have qq44 := @Cash.Proof.cLeaf (Scale.R g) qq7 qq43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
            let qq45 := Cash.Proof.pre t 1 (Cash.Proof.pre (Pt.d Y Z) 2 Cash.Proof.eps)
            have qq46 := @Cash.Proof.cLeaf (Scale.R g) qq7 qq45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
            have qq47 := Cash.Proof.both _ _ _ _ _ _ _ qq44 qq46 (@Cash.Proof.azl (Scale.R g) qq7 Cash.Proof.z)
            have qq48 := Cash.Proof.normSub _ _ _ _ _ qq24 (Cash.Proof.normNeg _ _ _ qq42 qq47) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
            let qq49 := Cash.Proof.pre qq2 2 Cash.Proof.eps
            have qq50 := @Cash.Proof.cLeaf (Scale.R g) qq7 qq49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
            have qq51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.powDouble _ _ qq2 1 _ _ (@Cash.Proof.normPowOne _ _ qq2 _ (@Cash.Proof.normAtom _ _ qq2)) (@Cash.Proof.mLeaf _ _ _ _ _ _ _ _ (@Cash.Proof.preB _ _ qq2 _ _ _ 1 1
              (@Cash.Proof.epsL (Scale.R g) qq7 Cash.Proof.eps)) rfl)) qq50
            have qq52 := Cash.Proof.normSub _ _ _ _ _ qq48 qq51 (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
            have qq53 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq52 (@Pt.d_seg_sq _ A V Y Z (X i) _ p q)
            have qq54 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) qq7 Cash.Proof.eps) rfl
            have qq55 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (Scale.R g) qq7 2) qq54
            have qq56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) qq7 qq49) rfl
            have qq57 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.powDouble _ _ qq2 1 _ _ (@Cash.Proof.normPowOne _ _ qq2 _ (@Cash.Proof.normAtom _ _ qq2)) (@Cash.Proof.mLeaf _ _ _ _ qq49 _ _ _ (@Cash.Proof.preB _ _ qq2 _ _ _ 1 1
              (@Cash.Proof.epsL (Scale.R g) qq7 Cash.Proof.eps)) rfl)) qq55 qq56
            have qq58 := Eq.trans (@Cash.Rules.div_rule (Scale.R g) qq7 (qq2 ^ 2) 2) qq57
            have qq59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) qq7 qq11) rfl
            have qq60 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq8 qq10) qq55 qq59
            have qq61 := Eq.trans (@Cash.Rules.div_rule (Scale.R g) qq7 (qq4 ^ 2) 2) qq60
            have qq62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL (Scale.R g) qq7 qq11) rfl
            have qq63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq13 rfl
            have qq64 := Cash.Proof.mulL _ _ _ _ _ _ qq62 qq63 (@Cash.Proof.aj _ _ _ _)
            have qq65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) qq7 qq20) rfl
            have qq66 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq17 qq19) qq55 qq65
            have qq67 := Eq.trans (@Cash.Rules.div_rule (Scale.R g) qq7 (qq5 ^ 2) 2) qq66
            have qq68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq21 rfl
            have qq69 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq7 t) qq67 qq68
            have qq70 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ qq28 qq61 qq64) qq69 (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
            have qq71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) qq7 qq43) rfl
            have qq72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) qq7 qq45) rfl
            have qq73 := Cash.Proof.mulL _ _ _ _ _ _ qq71 qq72 (@Cash.Proof.aj _ _ _ _)
            have qq74 := Eq.trans (@Cash.Rules.div_rule _ _ _ _) (Cash.Proof.normMul _ _ _ _ _ qq42 qq55 qq73)
            have qq75 := @Cash.Proof.cLeaf (Scale.R g) qq7 qq43 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
            have qq76 := @Cash.Proof.cLeaf (Scale.R g) qq7 qq45 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
            have qq77 := Cash.Proof.both _ _ _ _ _ _ _ qq75 qq76 (@Cash.Proof.azl (Scale.R g) qq7 Cash.Proof.z)
            have qq78 := Cash.Proof.normSub _ _ _ _ _ qq70 (Cash.Proof.normNeg _ _ _ qq74 qq77) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
            have qq79 := @Cash.Proof.cLeaf (Scale.R g) qq7 qq11 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
            have qq80 := @Cash.Proof.cLeaf (Scale.R g) qq7 qq43 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
            have qq81 := Cash.Proof.both _ _ _ _ _ _ _ qq79 qq80 (@Cash.Proof.azl (Scale.R g) qq7 Cash.Proof.z)
            have qq82 := @Cash.Proof.cLeaf (Scale.R g) qq7 qq45 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
            let qq83 := Cash.Proof.pre t 1 qq11
            have qq84 := @Cash.Proof.cLeaf (Scale.R g) qq7 qq83 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
            let qq85 := Cash.Proof.pre t 1 qq20
            have qq86 := @Cash.Proof.cLeaf (Scale.R g) qq7 qq85 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
            have qq87 := Cash.Proof.both _ _ _ _ _ _ _ qq84 qq86 (@Cash.Proof.azl (Scale.R g) qq7 Cash.Proof.z)
            have qq88 := Cash.Proof.both _ _ _ _ _ _ _ qq82 qq87 (@Cash.Proof.azl (Scale.R g) qq7 Cash.Proof.z)
            have qq89 := Cash.Proof.both _ _ _ _ _ _ _ qq81 qq88 (@Cash.Proof.azl (Scale.R g) qq7 Cash.Proof.z)
            have qq90 := Cash.Proof.normSub _ _ _ _ _ qq58 (Cash.Proof.normNeg _ _ _ qq78 qq89) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
            have qq92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) qq7 qq45) rfl
            have qq93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) qq7 qq83) rfl
            have qq94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) qq7 qq85) rfl
            have qq95 := Cash.Proof.mulL _ _ _ _ _ _ qq93 qq94 (@Cash.Proof.aj _ _ _ _)
            let qq96 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq45
            let qq97 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq83) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq85)
            have qq98 := Cash.Proof.mulL _ _ _ _ _ _ qq92 qq95 (@Cash.Proof.aj (Scale.R g) qq7 qq96 qq97)
            have qq99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) qq7 qq49) rfl
            have qq100 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) qq7 qq11) rfl
            have qq101 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) qq7 qq43) rfl
            have qq102 := Cash.Proof.mulL _ _ _ _ _ _ qq100 qq101 (@Cash.Proof.aj _ _ _ _)
            let qq103 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq11) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq43)
            let qq104 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq49
            have qq105 := Cash.Proof.mulL _ _ _ _ _ _ qq102 qq99 (@Cash.Proof.aj (Scale.R g) qq7 qq103 qq104)
            have qq106 := @Cash.Proof.aj (Scale.R g) qq7 (Cash.Proof.node qq103 qq104) (Cash.Proof.node qq96 qq97)
            have qq108 := @Cash.Proof.cLeaf (Scale.R g) qq7 qq49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
            have qq109 := @Cash.Proof.cLeaf (Scale.R g) qq7 qq11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
            have qq110 := @Cash.Proof.cLeaf (Scale.R g) qq7 qq43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
            have qq111 := Cash.Proof.both _ _ _ _ _ _ _ qq109 qq110 (@Cash.Proof.azl (Scale.R g) qq7 Cash.Proof.z)
            have qq112 := Cash.Proof.both _ _ _ _ _ _ _ qq111 qq108 (@Cash.Proof.azl (Scale.R g) qq7 Cash.Proof.z)
            have qq113 := @Cash.Proof.cLeaf (Scale.R g) qq7 qq45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
            have qq114 := @Cash.Proof.cLeaf (Scale.R g) qq7 qq83 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
            have qq115 := @Cash.Proof.cLeaf (Scale.R g) qq7 qq85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
            have qq116 := Cash.Proof.both _ _ _ _ _ _ _ qq114 qq115 (@Cash.Proof.azl (Scale.R g) qq7 Cash.Proof.z)
            have qq117 := Cash.Proof.both _ _ _ _ _ _ _ qq113 qq116 (@Cash.Proof.azl (Scale.R g) qq7 Cash.Proof.z)
            have qq118 := Cash.Proof.both _ _ _ _ _ _ _ qq112 qq117 (@Cash.Proof.azl (Scale.R g) qq7 Cash.Proof.z)
            have qq120 := fun (qq1 : ¬qq2 ^ 2 / 2 ≤ (1 - t) * (qq4 ^ 2 / 2) + t * (qq5 ^ 2 / 2) - t * (1 - t) * Pt.d Y Z ^ 2 / 2) => have qq91 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq90 (@Cash.Proof.negLE _ _ _ _ qq1) :);
              have qq107 := (Cash.Proof.hmul _ _ _ _ _ qq91 (@Cash.Proof.hpos (Scale.R g) qq7 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq105 qq98 qq106) :); have qq119 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq53 qq107 qq118 :);
              (Cash.Proof.hfalse qq119 :)
            exact Classical.byContradiction qq120)

@[simp] theorem fid_diag : fid w (fun _ => Z) Y = Y.d Z ^ 2/2 := by
  rw [fid,Weights.E_const]

theorem fid_unary : fid .unary X Y = Y.d (X .a) ^ 2/2 := by
  rw [fid,Weights.E_unary]

end

section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

set_option maxHeartbeats 4000000 in
theorem le_by_small {a b : K} (c : K) (h : ∀ t, 0 < t → t < 1 → a ≤ b + c*t) :
    a ≤ b := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q4 := a - b + |c| + 1
   let q5 := (a - b) / q4
   let q6 : (Cash.Proof.Setup K) := { f := qi1, o := qi2, h := qi3 }
   let q7 := Cash.Proof.pre b 1 Cash.Proof.eps
   have q8 := @Cash.Proof.cLeaf K q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom K q6 b) q8
   let q10 := Cash.Proof.pre a 1 Cash.Proof.eps
   let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
   have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom K q6 a) q9 (@Cash.Proof.ajs K q6 q11 q12)
   let q16 := q4⁻¹
   have q18 := fun (q15 : 0 < q16) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub K _ q16 _ _ _ _ (@Cash.Proof.normAtom K _ q16) (@Cash.Proof.normNeg K _ _ _ _ (@Cash.Proof.normZero K _) (@Cash.Proof.azl K _ _))
     (@Cash.Proof.azr K _ _)) q15
   have q20 := Cash.Proof.normAdd _ _ _ _ _ q13 (@Cash.Proof.normAtom K q6 (|c|)) (@Cash.Proof.left0 K _ q12 q11 _ _ _ (@Cash.Proof.ajs K _ q12 _) (@Cash.Proof.aj K _ _ q11))
   let q21 := Cash.Proof.pre |c| 1 Cash.Proof.eps
   let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
   let q23 : K := Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps
   let q24 := Cash.Proof.node q23 q22
   have q25 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs K q6 q22 q23) (@Cash.Proof.aj K q6 q24 q12)
   have q26 := @Cash.Proof.aj K q6 (Cash.Proof.node q24 q12) q11
   have q27 := Cash.Proof.normAdd _ _ _ _ _ q20 (@Cash.Proof.normOne K q6) (Cash.Proof.left0 _ _ _ _ _ q25 q26)
   have q28 := @Cash.Proof.cLeaf K q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q29 := @Cash.Proof.cLeaf K q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q30 := @Cash.Proof.cLeaf K q6 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q31 := Cash.Proof.both _ _ _ _ _ _ _ q29 q30 (@Cash.Proof.azl K q6 Cash.Proof.z)
   have q32 := @Cash.Proof.cLeaf K q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q33 := Cash.Proof.both _ _ _ _ _ _ _ q31 q32 (@Cash.Proof.azl K q6 Cash.Proof.z)
   have q34 := Cash.Proof.both _ _ _ _ _ _ _ q33 q28 (@Cash.Proof.azl K q6 Cash.Proof.z)
   have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero K q6) (Cash.Proof.normNeg _ _ _ q27 q34) (@Cash.Proof.azl K _ _)
   have q37 := fun (q19 : q4 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q35 q19
   have q38 := And.right (And.right (@Cash.Rules.inv_rule K q6 q4))
   let q40 : K := Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps
   let q41 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
   let q42 := Cash.Proof.node q40 q41
   let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
   let q44 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   have q45 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero K q6) (@Cash.Proof.azl K q6 Cash.Proof.z)
   have q46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom K q6 (|c|)) q45 (@Cash.Proof.azr K q6 q22)
   have q47 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q46 (And.left (@Cash.Rules.abs_rule K q6 c))
   have q48 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos K q6 (⟨1, 0, 0⟩) rfl) q47 (@Cash.Proof.aj K q6 q23 q22)
   have q50 := @Cash.Proof.cLeaf K q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q51 := @Cash.Proof.cLeaf K q6 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q52 := Cash.Proof.both _ _ _ _ _ _ _ q50 q51 (@Cash.Proof.azl K q6 Cash.Proof.z)
   have q53 := Cash.Proof.both _ _ _ _ _ _ _ q52 q8 (@Cash.Proof.azl K q6 Cash.Proof.z)
   have q54 := @Cash.Proof.cLeaf K q6 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q55 := @Cash.Proof.both K _ (Cash.Proof.node q42 q43) q44 (Cash.Proof.node q24 q12) q11 Cash.Proof.z Cash.Proof.z Cash.Proof.z q53 q54 (@Cash.Proof.azl K q6 Cash.Proof.z)
   let q59 := Cash.Proof.pre q16 1 Cash.Proof.eps
   have q60 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL K q6 q59)
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q60 (@Eq.refl Bool true)
   have q62 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL K q6 q59)
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 rfl
   let q64 := Cash.Proof.pre b 1 q59
   let q65 := Cash.Proof.leaf ⟨0, 1, 0⟩ q64
   let q66 := Cash.Proof.pre a 1 q59
   let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
   have q68 := Cash.Proof.mulL _ _ _ _ _ _ q61 q63 (@Cash.Proof.ajs K q6 q65 q67)
   have q69 := Eq.trans (@Cash.Rules.div_rule K q6 (a - b) q4) (@Cash.Proof.normMul K _ _ q16 _ _ _ q13 (@Cash.Proof.normAtom K _ q16) q68)
   have q70 := @Cash.Proof.cLeaf K q6 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q71 := @Cash.Proof.cLeaf K q6 q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q72 := Cash.Proof.leaf ⟨0, 1, 0⟩ q66
   have q73 := @Cash.Proof.both K _ q67 q65 q72 (Cash.Proof.leaf ⟨1, 0, 0⟩ q64) Cash.Proof.z Cash.Proof.z Cash.Proof.z q70 q71 (@Cash.Proof.azl K q6 Cash.Proof.z)
   have q74 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero K q6) (Cash.Proof.normNeg _ _ _ q69 q73) (@Cash.Proof.azl K _ _)
   have q79 := And.left (And.right (@Cash.Rules.abs_rule K q6 c))
   have q80 := @Cash.Proof.cLeaf K q6 (Cash.Proof.pre c 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q81 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom K q6 c) q80
   have q82 := @Cash.Proof.ajs K q6 q22 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps))
   have q83 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom K q6 (|c|)) q81 q82
   have q84 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q83 q79
   let q85 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q86 := Cash.Proof.preR c _ _ _ 1 (@Cash.Proof.epsR K q6 q85)
   have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q86 (@Eq.refl Bool true)
   have q88 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL K q6 q21)
   have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q88 rfl
   let q90 := Cash.Proof.pre c 1 q85
   let q91 := Cash.Proof.pre q5 1 q21
   let q92 := Cash.Proof.leaf ⟨1, 0, 0⟩ q91
   have q93 := @Cash.Proof.ajs K q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q90) q92
   have q95 := @Cash.Proof.preL K _ b Cash.Proof.eps q85 q85 1 (@Cash.Proof.epsL K q6 q85)
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q95 (@Eq.refl Bool true)
   have q97 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL K q6 q85)
   have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
   let q99 := Cash.Proof.pre b 1 q85
   let q100 := Cash.Proof.leaf ⟨0, 1, 0⟩ q99
   let q101 := Cash.Proof.pre a 1 q85
   let q102 := Cash.Proof.leaf ⟨1, 0, 0⟩ q101
   have q103 := Cash.Proof.mulL _ _ _ _ _ _ q96 q98 (@Cash.Proof.ajs K q6 q100 q102)
   have q104 := Cash.Proof.preL c _ _ _ 1 (@Cash.Proof.epsL K q6 q85)
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 rfl
   let q106 := Cash.Proof.leaf ⟨1, 0, 0⟩ q85
   let q107 := Cash.Proof.leaf ⟨1, 0, 0⟩ q90
   have q108 := @Cash.Proof.normMul K _ c q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps)) q106 q107 (@Cash.Proof.normAtom K q6 c) (@Cash.Proof.normAtom K q6 q5) q105
   have q109 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom K q6 b) q108 (@Cash.Proof.aj K q6 q43 q107)
   have q110 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom K q6 a) q28
   have q111 := Cash.Proof.normSub _ _ _ _ _ q109 q110 (@Cash.Proof.left1 K _ q43 q107 q44 _ _ (@Cash.Proof.aj K _ q107 q44) (@Cash.Proof.aj K _ q43 _))
   have q114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL K q6 Cash.Proof.eps) rfl
   have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR K q6 q21) rfl
   have q116 := Cash.Proof.mulL _ _ _ _ _ _ q114 q115 (@Cash.Proof.aj K q6 q40 q41)
   have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL K q6 q66) (@Eq.refl Bool true)
   have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR K _ a q21 q59 _ 1 (@Cash.Proof.preL K _ _ _ q59 q59 1 (@Cash.Proof.epsL K q6 q59))) rfl
   let q119 := Cash.Proof.pre |c| 1 q59
   let q120 := Cash.Proof.pre a 1 q119
   let q121 := Cash.Proof.leaf ⟨1, 0, 0⟩ q120
   have q122 := Cash.Proof.mulL _ _ _ _ _ _ q117 q118 (@Cash.Proof.ajs K q6 q67 q121)
   let q123 := Cash.Proof.node q121 q67
   have q124 := Cash.Proof.mulR _ _ _ _ _ _ q116 q122 (@Cash.Proof.aj K q6 q42 q123)
   have q125 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR K q6 q7) rfl
   have q126 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR a _ _ _ 1 q60) rfl
   let q127 := Cash.Proof.pre a 1 q64
   let q128 := Cash.Proof.leaf ⟨0, 1, 0⟩ q127
   have q129 := Cash.Proof.mulR _ _ _ _ _ _ q125 q126 (@Cash.Proof.ajs K q6 q43 q128)
   let q130 := Cash.Proof.node q128 q41
   have q131 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs K q6 q41 q128) (@Cash.Proof.aj K q6 q40 q130)
   let q132 := Cash.Proof.node q43 q67
   have q133 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs K q6 q67 q43) (@Cash.Proof.aj K q6 q121 q132)
   let q134 := Cash.Proof.node q121 q132
   have q135 := @Cash.Proof.aj K q6 (Cash.Proof.node q40 q130) q134
   have q136 := Cash.Proof.mulL _ _ _ _ _ _ q124 q129 (Cash.Proof.both _ _ _ _ _ _ _ q131 q133 q135)
   have q137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL K q6 q64) (@Eq.refl Bool true)
   have q138 := Cash.Proof.preL (|c|) _ _ _ 1 (@Cash.Proof.epsL K q6 q59)
   have q139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR b _ _ _ 1 q138) rfl
   let q140 := Cash.Proof.pre b 1 q119
   let q141 := Cash.Proof.leaf ⟨0, 1, 0⟩ q140
   have q142 := Cash.Proof.mulL _ _ _ _ _ _ q137 q139 (@Cash.Proof.ajs K q6 q65 q141)
   have q143 := Cash.Proof.preB b _ _ _ 1 1 (@Cash.Proof.epsL K q6 q59)
   have q144 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q143 rfl
   let q145 := Cash.Proof.node q141 q65
   let q146 := Cash.Proof.pre b 2 q59
   let q147 := Cash.Proof.leaf ⟨1, 0, 0⟩ q146
   have q148 := Cash.Proof.mulL _ _ _ _ _ _ q142 q144 (@Cash.Proof.aj K q6 q145 q147)
   have q149 := Cash.Proof.mulR _ _ _ _ _ _ q136 q148 (@Cash.Proof.aj K _ _ _)
   have q150 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL K q6 q64)
   have q151 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q150 rfl
   have q152 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR K q6 q10) rfl
   have q153 := Cash.Proof.preB a _ _ _ 1 1 (@Cash.Proof.epsL K q6 q59)
   have q154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q153 rfl
   let q155 := Cash.Proof.pre a 2 q59
   let q156 := Cash.Proof.leaf ⟨1, 0, 0⟩ q155
   have q157 := Cash.Proof.mulR _ _ _ _ _ _ q152 q154 (@Cash.Proof.ajs K q6 q44 q156)
   have q158 := @Cash.Proof.ajs K q6 (Cash.Proof.node q156 q44) q128
   have q159 := @Cash.Proof.aLeaf K q6 q127 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q160 := Cash.Proof.leaf ⟨0, 2, 0⟩ q127
   have q161 := Cash.Proof.left0 _ _ _ _ _ q159 (@Cash.Proof.aj K q6 q160 q41)
   let q162 := Cash.Proof.node q160 q41
   have q163 := Cash.Proof.left1 _ _ _ _ _ q161 (@Cash.Proof.aj K q6 q40 q162)
   let q164 := Cash.Proof.node q40 q162
   have q165 := Cash.Proof.left0 _ _ _ _ _ q163 (@Cash.Proof.aj K q6 q164 q134)
   let q166 := Cash.Proof.node q156 q65
   have q167 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs K q6 q65 q156) (@Cash.Proof.aj K q6 q141 q166)
   let q168 := Cash.Proof.node q141 q166
   let q169 := Cash.Proof.node q147 q44
   have q170 := Cash.Proof.both _ _ _ _ _ _ _ q167 (@Cash.Proof.aj K q6 q147 q44) (@Cash.Proof.aj K q6 q168 q169)
   have q171 := @Cash.Proof.aj K q6 (Cash.Proof.node q164 q134) (Cash.Proof.node q168 q169)
   have q172 := Cash.Proof.mulL _ _ _ _ _ _ q149 (Cash.Proof.mulR _ _ _ _ _ _ q157 q151 q158) (Cash.Proof.both _ _ _ _ _ _ _ q165 q170 q171)
   have q174 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR K q6 q66) (@Eq.refl Bool true)
   have q175 := @Cash.Proof.preR K _ (|c|) q59 Cash.Proof.eps q59 1 (@Cash.Proof.epsR K q6 q59)
   have q176 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL K _ a q59 q21 q119 1 q175) (@Eq.refl Bool true)
   have q177 := @Cash.Proof.mulR K _ q23 q22 q67 q67 q121 q123 q174 q176 (@Cash.Proof.ajs K q6 q67 q121)
   have q178 := Cash.Proof.preR b _ _ _ 1 (@Cash.Proof.epsR K q6 q59)
   have q179 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL a _ _ _ 1 q178) rfl
   have q180 := @Cash.Proof.mulR K _ q24 q12 q67 q123 q128 (Cash.Proof.node q128 q123) q177 q179 (@Cash.Proof.ajs K q6 q123 q128)
   have q181 := Cash.Proof.preB a _ _ _ 1 1 (@Cash.Proof.epsR K q6 q59)
   have q182 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q181 rfl
   have q183 := @Cash.Proof.aj K q6 (Cash.Proof.node q128 q123) q156
   have q184 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR K q6 q64) (@Eq.refl Bool true)
   have q185 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL b _ _ _ 1 q175) rfl
   have q186 := @Cash.Proof.mulR K _ q23 q22 q65 q65 q141 q145 q184 q185 (@Cash.Proof.ajs K q6 q65 q141)
   have q187 := Cash.Proof.preB b _ _ _ 1 1 (@Cash.Proof.epsR K q6 q59)
   have q188 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q187 rfl
   have q189 := @Cash.Proof.mulR K _ q24 q12 q65 q145 q147 (Cash.Proof.node q145 q147) q186 q188 (@Cash.Proof.aj K q6 q145 q147)
   have q190 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR K q6 q64)
   have q191 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q190 rfl
   have q192 := @Cash.Proof.ajs K q6 (Cash.Proof.node q145 q147) q128
   have q193 := @Cash.Proof.left0 K _ q128 q123 q128 q160 (Cash.Proof.node q160 q123) q159 (@Cash.Proof.aj K q6 q160 q123)
   have q194 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj K q6 q156 q65) (@Cash.Proof.aj K q6 q141 q166)
   have q195 := @Cash.Proof.right0 K _ q145 q147 q156 q168 (Cash.Proof.node q168 q147) q194 (@Cash.Proof.aj K q6 q168 q147)
   have q196 := @Cash.Proof.aj K q6 (Cash.Proof.node q160 q123) (Cash.Proof.node q168 q147)
   have q197 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q180 q182 q183) (Cash.Proof.mulR _ _ _ _ _ _ q189 q191 q192) (Cash.Proof.both _ _ _ _ _ _ _ q193 q195 q196)
   have q198 := @Cash.Proof.cLeaf K q6 q146 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q199 := @Cash.Proof.cLeaf K q6 q140 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q200 := @Cash.Proof.cLeaf K q6 q155 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q201 := @Cash.Proof.both K _ q156 q65 (Cash.Proof.leaf ⟨0, 1, 0⟩ q155) (Cash.Proof.leaf ⟨1, 0, 0⟩ q64) Cash.Proof.z Cash.Proof.z Cash.Proof.z q200 q71 (@Cash.Proof.azl K q6 Cash.Proof.z)
   have q202 := Cash.Proof.both _ _ _ _ _ _ _ q199 q201 (@Cash.Proof.azl K q6 Cash.Proof.z)
   have q203 := Cash.Proof.both _ _ _ _ _ _ _ q202 q198 (@Cash.Proof.azl K q6 Cash.Proof.z)
   have q204 := @Cash.Proof.cLeaf K q6 q127 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q205 := @Cash.Proof.cLeaf K q6 q120 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q206 := Cash.Proof.leaf ⟨0, 1, 0⟩ q120
   have q207 := @Cash.Proof.both K _ q121 q67 q206 q72 Cash.Proof.z Cash.Proof.z Cash.Proof.z q205 q70 (@Cash.Proof.azl K q6 Cash.Proof.z)
   have q208 := Cash.Proof.both _ _ _ _ _ _ _ q204 q207 (@Cash.Proof.azl K q6 Cash.Proof.z)
   have q209 := Cash.Proof.both _ _ _ _ _ _ _ q208 q203 (@Cash.Proof.azl K q6 Cash.Proof.z)
   have q210 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q69 q27 q197) q209
   let q211 := Cash.Proof.node q12 q72
   have q212 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj K q6 q12 q72) (@Cash.Proof.aj K q6 q206 q211)
   let q213 := Cash.Proof.leaf ⟨2, 0, 0⟩ q127
   let q214 := Cash.Proof.node q206 q211
   have q215 := Cash.Proof.right1 _ _ _ _ _ q212 (@Cash.Proof.aj K q6 q213 q214)
   let q216 := Cash.Proof.leaf ⟨0, 1, 0⟩ q146
   let q217 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q140) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q155) (Cash.Proof.leaf ⟨1, 0, 0⟩ q64))
   let q218 := Cash.Proof.node q216 q11
   have q219 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs K q6 q11 q216) (@Cash.Proof.aj K q6 q217 q218)
   let q220 := Cash.Proof.node q217 q218
   have q221 := @Cash.Proof.aj K q6 (Cash.Proof.node q213 q214) q220
   have q222 := Cash.Proof.normSub _ _ _ _ _ q13 q210 (Cash.Proof.both _ _ _ _ _ _ _ q215 q219 q221)
   have q224 := Cash.Proof.right0 _ _ _ _ _ q29 (@Cash.Proof.azl K q6 q41)
   have q225 := Cash.Proof.both _ _ _ _ _ _ _ q224 q32 (@Cash.Proof.azr K q6 q41)
   have q226 := Cash.Proof.both _ _ _ _ _ _ _ q225 q28 (@Cash.Proof.azr K q6 q41)
   let q234 := Cash.Proof.node q213 q22
   have q235 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs K q6 q22 q213) (@Cash.Proof.aj K q6 q23 q234)
   let q236 := Cash.Proof.node q23 q234
   have q237 := Cash.Proof.right0 _ _ _ _ _ q235 (@Cash.Proof.aj K q6 q236 q214)
   have q238 := @Cash.Proof.aj K q6 (Cash.Proof.node q236 q214) q220
   have q240 := Cash.Proof.both _ _ _ _ _ _ _ q204 q51 (@Cash.Proof.azl K q6 Cash.Proof.z)
   have q241 := Cash.Proof.both _ _ _ _ _ _ _ q50 q240 (@Cash.Proof.azl K q6 Cash.Proof.z)
   have q242 := Cash.Proof.both _ _ _ _ _ _ _ q8 q70 (@Cash.Proof.azl K q6 Cash.Proof.z)
   have q243 := Cash.Proof.both _ _ _ _ _ _ _ q205 q242 (@Cash.Proof.azl K q6 Cash.Proof.z)
   have q244 := Cash.Proof.both _ _ _ _ _ _ _ q241 q243 (@Cash.Proof.azl K q6 Cash.Proof.z)
   have q245 := Cash.Proof.both _ _ _ _ _ _ _ q198 q54 (@Cash.Proof.azl K q6 Cash.Proof.z)
   have q246 := Cash.Proof.both _ _ _ _ _ _ _ q202 q245 (@Cash.Proof.azl K q6 Cash.Proof.z)
   have q247 := Cash.Proof.both _ _ _ _ _ _ _ q244 q246 (@Cash.Proof.azl K q6 Cash.Proof.z)
   have q252 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd K _ _ _ _ q22 _ q13 (@Cash.Proof.normAtom K q6 (|c|)) (@Cash.Proof.left1 K _ q12 q11 q22 _ _ (@Cash.Proof.aj K _ q11 q22) (@Cash.Proof.aj K _ q12 _)))
     (@Cash.Proof.normOne K q6) (@Cash.Proof.left0 K _ q12 _ q23 _ _ (@Cash.Proof.ajs K _ q12 q23) (@Cash.Proof.aj K _ _ _))
   have q253 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR K q6 q85) rfl
   have q254 := Cash.Proof.preR b _ _ _ 1 (@Cash.Proof.epsR K q6 q85)
   have q255 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q254 rfl
   have q256 := @Cash.Proof.mulR K _ q23 q12 q106 q106 q100 (Cash.Proof.node q100 q106) q253 q255 (@Cash.Proof.ajs K q6 q106 q100)
   have q257 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR K q6 q85)
   have q258 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q257 rfl
   have q259 := @Cash.Proof.mulR K _ q11 q22 q106 q102 q92 (Cash.Proof.node q92 q102) q258 q89 (@Cash.Proof.ajs K q6 q102 q92)
   have q260 := @Cash.Proof.ajs K q6 (Cash.Proof.node q100 q106) (Cash.Proof.node q92 q102)
   have q261 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom K q6 q5) q252 (Cash.Proof.mulR _ _ _ _ _ _ q256 q259 q260)
   have q262 := @Cash.Proof.cLeaf K q6 q91 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q263 := @Cash.Proof.cLeaf K q6 q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q264 := @Cash.Proof.both K _ q92 q102 (Cash.Proof.leaf ⟨0, 1, 0⟩ q91) (Cash.Proof.leaf ⟨0, 1, 0⟩ q101) Cash.Proof.z Cash.Proof.z Cash.Proof.z q262 q263 (@Cash.Proof.azl K q6 Cash.Proof.z)
   have q265 := @Cash.Proof.cLeaf K q6 q99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q266 := @Cash.Proof.cLeaf K q6 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q267 := Cash.Proof.leaf ⟨1, 0, 0⟩ q99
   have q268 := @Cash.Proof.both K _ q100 q106 q267 (Cash.Proof.leaf ⟨0, 1, 0⟩ q85) Cash.Proof.z Cash.Proof.z Cash.Proof.z q265 q266 (@Cash.Proof.azl K q6 Cash.Proof.z)
   have q269 := Cash.Proof.both _ _ _ _ _ _ _ q264 q268 (@Cash.Proof.azl K q6 Cash.Proof.z)
   have q270 := Cash.Proof.normSub _ _ _ _ _ q13 (Cash.Proof.normNeg _ _ _ q261 q269) (@Cash.Proof.both K _ q12 q11 _ _ _ _ _ (@Cash.Proof.aj K _ q12 _) (@Cash.Proof.right1 K _ q267 _ q11 _ _ (@Cash.Proof.aj K _ q11 _)
     (@Cash.Proof.aj K _ q267 _)) (@Cash.Proof.aj K _ _ _))
   have q272 := @Cash.Proof.cLeaf K q6 q85 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q273 := @Cash.Proof.left1 K _ q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q85) q106 Cash.Proof.z q11 q272 (@Cash.Proof.azr K q6 q11)
   have q274 := Cash.Proof.left1 _ _ _ _ _ q273 (@Cash.Proof.aj K q6 q267 q11)
   let q275 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q91) (Cash.Proof.leaf ⟨0, 1, 0⟩ q101)
   have q276 := @Cash.Proof.aj K q6 (Cash.Proof.node q12 q275) (Cash.Proof.node q267 q11)
   have q278 := @Cash.Proof.right0 K _ q12 q275 q43 Cash.Proof.z q275 q8 (@Cash.Proof.azl K q6 q275)
   have q279 := @Cash.Proof.left1 K _ q107 q44 q11 Cash.Proof.z q107 q54 (@Cash.Proof.azr K q6 q107)
   have q280 := @Cash.Proof.right1 K _ q267 q11 (Cash.Proof.node q107 q44) q107 (Cash.Proof.node q267 q107) q279 (@Cash.Proof.aj K q6 q267 q107)
   have q281 := @Cash.Proof.aj K q6 q275 (Cash.Proof.node q267 q107)
   have q286 := fun (q1 : ¬a ≤ b) => have q14 := (@Cash.Proof.certify _ q6 Cash.Proof.Kind.gt _ _ _ q13 (Eq.mp (propext (@not_le K qi2 a b)) q1) :); have q49 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q48 q14
     (@Cash.Proof.right0 K _ q12 q11 q24 _ _ (@Cash.Proof.aj K q6 q24 q12) q26) :); have q57 := (fun (q39 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.node (Cash.Proof.node q42 q43) q44)) =>
     have q56 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q39 q49 q55 :); (Cash.Proof.hfalse q56 :) :); have q58 := (Or.resolve_right (Or.imp q18 q37 (And.left q38)) q57 :); have q77 := (fun (q3 : ¬0 < q5) =>
     have q75 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q74 (Cash.Proof.negLT _ _ _ q3) :); have q76 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q14 q58 q68) q75 q73 :); (Cash.Proof.hfalse q76 :) :);
     have q78 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub K _ _ _ _ _ _ (@Cash.Proof.normAtom K _ _) (@Cash.Proof.normNeg K _ _ _ _ (@Cash.Proof.normZero K _) (@Cash.Proof.azl K _ _)) (@Cash.Proof.azr K _ _))
     (Classical.byContradiction q77) :); have q94 := (Cash.Proof.hmul _ _ _ _ _ q78 q84 (Cash.Proof.mulR _ _ _ _ _ _ q87 q89 q93) :); have q227 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos K q6 (⟨1, 0, 0⟩) rfl) q14
     (@Cash.Proof.right0 K _ q12 q11 q23 _ _ (@Cash.Proof.aj K _ q23 q12) (@Cash.Proof.aj K _ _ q11)) :); have q231 := (fun (q223 : ¬q4 ≠ 0) => have q228 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub K _ _ q4 _ _ _
     (@Cash.Proof.normZero K q6) (Cash.Proof.normNeg _ _ _ q27 q34) (@Cash.Proof.azl K _ _)) (@Classical.byContradiction _ q223) :); have q229 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q227 q228 q226 :);
     have q230 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q47 q229 q30 :); (Cash.Proof.hfalse q230 :) :); have q232 := (div_mul_cancel₀ (a - b) (Classical.byContradiction q231) :);
     have q233 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q222 q232 :); have q239 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q48 q233 (Cash.Proof.right0 _ _ _ _ _ q237 q238) :); have q249 := (fun (q112 : ¬q5 < 1) =>
     have q113 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub K _ q5 _ _ q40 _ q69 (@Cash.Proof.normNeg K _ _ q23 q40 (@Cash.Proof.normOne K q6) q29) (@Cash.Proof.left0 K _ q67 q65 q40 _ _ (@Cash.Proof.ajs K _ q67 q40)
     (@Cash.Proof.aj K _ _ q65))) (Cash.Proof.negLT _ _ _ q112) :); have q173 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q49 q113 q172 :); have q248 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q173 q239 q247 :);
     (Cash.Proof.hfalse q248 :) :); have q250 := (h _ (Classical.byContradiction q77) (Classical.byContradiction q249) :); have q251 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q111 q250 :);
     have q271 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q270 q232 :); have q277 := (Cash.Proof.hadd _ _ _ _ _ q271 q78 (Cash.Proof.left1 _ _ _ _ _ q274 q276) :); have q282 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q251 q277
     (Cash.Proof.both _ _ _ _ _ _ _ q278 q280 q281) :); have q283 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q14 q78 q103) q282 (@Cash.Proof.both K _ q102 q100 q275 _ _ q107 _
     (@Cash.Proof.right1 K _ _ _ q102 _ _ q263 (@Cash.Proof.azr K _ _)) (@Cash.Proof.right0 K _ q267 q107 q100 _ q107 q265 (@Cash.Proof.azl K _ q107)) (@Cash.Proof.aj K _ _ q107)) :);
     have q284 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q94 q283 (@Cash.Proof.both K _ q92 _ _ q107 _ _ _ q262 (@Cash.Proof.cLeaf K _ q90 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl K q6 Cash.Proof.z)) :);
     (Classical.byContradiction (fun (q2 : ¬False) => Cash.Proof.hfalse q284) :)
   exact Decidable.byContradiction q286)

end

/-- A possibly infinite loss, presented by a relation of prices.
No requirement to be upward closed or single-valued. -/
structure Tariff (V : A.Obj) where
  rate : V.Pt → g.R → Prop
  nonneg {X c} : rate X c → 0 ≤ c
  zero : rate 0 0
  shift {X c} : rate X c → ∀ a, rate (X.shift a) c
  seg {X Y c e} : rate X c → rate Y e → ∀ {t : g.R}, 0 ≤ t → t ≤ 1 →
    ∃ z, rate (X.seg Y t) z ∧ z ≤ (1-t)*c+t*e
  sort {X Y c e} : rate X c → rate Y e →
    ∃ z w, rate (X ⊓ Y) z ∧ rate (X ⊔ Y) w ∧ z+w ≤ c+e

def Loss.tariff (L : Loss V) : Tariff V where
  rate X c := L X = c
  nonneg := by rintro _ _ rfl; (set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1
                                have q2 := @Scale.instIsStrictOrderedRingR g
                                let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                                have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _))
                                  (@Cash.Proof.azr _ _ _)) (@nonneg g A V L qi1)
                                have q5 := @Cash.Proof.normAtom (Scale.R g) q3 (L.toFun qi1)
                                have q6 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (L.toFun qi1) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q7 := @Cash.Proof.azl (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (L.toFun qi1) 1 Cash.Proof.eps))
                                have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) (Cash.Proof.normNeg _ _ _ q5 q6) q7
                                have q11 := fun (q1 : ¬0 ≤ L.toFun qi1) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q8 (Cash.Proof.negLE _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q4 q9 q6) :)
                                exact Classical.byContradiction q11)
  zero := L.zero
  shift := by rintro _ _ rfl; exact L.shift _
  seg := by rintro _ _ _ _ rfl rfl t p q; exact ⟨_,rfl,L.convex _ _ p q⟩
  sort := by rintro _ _ _ _ rfl rfl; exact ⟨_,_,rfl,rfl,L.sort ..⟩

namespace Tariff

/-- Optimizing output and incurred rate. -/
structure Best (L : Tariff V) (w : Weights) (X : Pin → V.Pt) (Y : V.Pt) (c : g.R) : Prop where
  rate : L.rate Y c
  le {Z e} : L.rate Z e → c + fid w X Y ≤ e + fid w X Z

namespace Best
variable {L : Tariff V} {w : Weights} {X X' : Pin → V.Pt} {Y Z : V.Pt} {c e : g.R}
variable (h : L.Best w X Y c)
include h

theorem gap (r : L.rate Z e) :
    c + fid w X Y + Y.d Z ^ 2/2 ≤ e + fid w X Z := by
  refine le_by_small (Y.d Z ^ 2/2) fun t p q => ?_
  obtain ⟨z,hz,u⟩ := L.seg h.rate r p.le q.le
  apply le_of_mul_le_mul_left _ p
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := Pt.d Y Z ^ 2
   have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have qq4 := @Scale.instIsStrictOrderedRingR g
   let qq5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := qq4 }
   have qq6 := @Cash.Proof.normAtom (Scale.R g) qq5 (fid w X (Pt.seg Y Z t))
   have qq7 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq5 z) qq6 (@Cash.Proof.ajs _ _ _ _)
   have qq8 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq5 c) (@Cash.Proof.normAtom (Scale.R g) qq5 (fid w X Y)) (@Cash.Proof.ajs _ _ _ _)
   let qq9 := Cash.Proof.pre (fid w X Y) 1 Cash.Proof.eps
   have qq10 := @Cash.Proof.cLeaf (Scale.R g) qq5 qq9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq11 := Cash.Proof.pre c 1 Cash.Proof.eps
   have qq12 := @Cash.Proof.cLeaf (Scale.R g) qq5 qq11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq13 := Cash.Proof.both _ _ _ _ _ _ _ qq10 qq12 (@Cash.Proof.azl (Scale.R g) qq5 Cash.Proof.z)
   have qq14 := @Cash.Proof.aj (Scale.R g) qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre z 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq11)
   let qq15 := Cash.Proof.pre (fid w X (Pt.seg Y Z t)) 1 Cash.Proof.eps
   let qq16 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq15
   let qq17 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre z 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq11)
   have qq18 := Cash.Proof.left1 _ _ _ _ _ qq14 (@Cash.Proof.aj (Scale.R g) qq5 qq16 qq17)
   let qq19 := Cash.Proof.node qq16 qq17
   have qq20 := @Cash.Proof.aj (Scale.R g) qq5 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq9) qq19
   have qq21 := @Cash.Proof.normSub _ qq5 _ _ _ _ _ qq7 (Cash.Proof.normNeg _ _ _ qq8 qq13) (Cash.Proof.right1 _ _ _ _ _ qq18 qq20)
   have qq22 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq21 (le h hz)
   have qq23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) qq5 qq9) rfl
   have qq24 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) qq5 qq9)
   have qq25 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq24 rfl
   have qq26 := Cash.Proof.mulL _ _ _ _ _ _ qq23 qq25 (@Cash.Proof.aj _ _ _ _)
   have qq27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub _ _ _ t _ _ _ (@Cash.Proof.normOne _ _) (@Cash.Proof.normNeg _ _ t _ _ (@Cash.Proof.normAtom _ _ t) (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _))
     (@Cash.Proof.normAtom (Scale.R g) qq5 (fid w X Y)) qq26
   let qq28 := Cash.Proof.pre (fid w X Z) 1 Cash.Proof.eps
   have qq29 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) qq5 qq28)
   have qq30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq29 rfl
   have qq31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq5 t) (@Cash.Proof.normAtom (Scale.R g) qq5 (fid w X Z)) qq30
   have qq32 := Cash.Proof.normAdd _ _ _ _ _ qq27 qq31 (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have qq33 := @Cash.Proof.epsR (Scale.R g) qq5 (Cash.Proof.pre t 1 Cash.Proof.eps)
   have qq34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq33 rfl
   have qq35 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) qq5 Cash.Proof.eps)
   have qq36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq35 rfl
   have qq37 := @Cash.Proof.ajs (Scale.R g) qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 2 Cash.Proof.eps))
   have qq38 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq5 t) (@Cash.Proof.normSub _ _ _ t _ _ _ (@Cash.Proof.normOne _ _) (@Cash.Proof.normNeg _ _ t _ _ (@Cash.Proof.normAtom (Scale.R g) qq5 t)
     (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _)) (Cash.Proof.mulR _ _ _ _ _ _ qq34 qq36 qq37)
   have qq39 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) qq5 (Pt.d Y Z))
   have qq40 := Cash.Proof.preB (Pt.d Y Z) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) qq5 Cash.Proof.eps)
   have qq41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq40 rfl
   let qq42 := Cash.Proof.pre (Pt.d Y Z) 2 Cash.Proof.eps
   have qq43 := Cash.Proof.preL t _ _ _ 2 (@Cash.Proof.epsL (Scale.R g) qq5 qq42)
   have qq44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq43 rfl
   have qq45 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) qq5 qq42)
   have qq46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq45 rfl
   have qq47 := Cash.Proof.mulL _ _ _ _ _ _ qq44 qq46 (@Cash.Proof.aj _ _ _ _)
   have qq48 := Cash.Proof.normMul _ _ _ _ _ qq38 (Cash.Proof.powDouble _ _ _ _ qq39 qq41) qq47
   have qq49 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) qq5 Cash.Proof.eps) rfl
   have qq50 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (Scale.R g) qq5 2) qq49
   let qq51 := Cash.Proof.pre t 2 qq42
   have qq52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) qq5 qq51) rfl
   let qq53 := Cash.Proof.pre t 1 qq42
   have qq54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) qq5 qq53) rfl
   have qq55 := Cash.Proof.mulL _ _ _ _ _ _ qq52 qq54 (@Cash.Proof.aj _ _ _ _)
   have qq56 := Eq.trans (@Cash.Rules.div_rule _ _ _ _) (Cash.Proof.normMul _ _ _ _ _ qq48 qq50 qq55)
   have qq57 := @Cash.Proof.cLeaf (Scale.R g) qq5 qq51 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have qq58 := @Cash.Proof.cLeaf (Scale.R g) qq5 qq53 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have qq59 := Cash.Proof.both _ _ _ _ _ _ _ qq57 qq58 (@Cash.Proof.azl (Scale.R g) qq5 Cash.Proof.z)
   have qq60 := Cash.Proof.normSub _ _ _ _ _ qq32 (Cash.Proof.normNeg _ _ _ qq56 qq59) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
     (@Cash.Proof.aj _ _ _ _))
   let qq61 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq53
   let qq62 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq15
   let qq63 := Cash.Proof.pre t 1 qq9
   let qq64 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq63
   let qq65 := Cash.Proof.node qq61 qq62
   have qq66 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) qq5 qq61 qq62) (@Cash.Proof.aj (Scale.R g) qq5 qq64 qq65)
   let qq67 := Cash.Proof.node qq64 qq65
   let qq68 := Cash.Proof.pre t 1 qq28
   let qq69 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq68
   have qq70 := Cash.Proof.left0 _ _ _ _ _ qq66 (@Cash.Proof.aj (Scale.R g) qq5 qq67 qq69)
   let qq71 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq9
   have qq72 := @Cash.Proof.aj (Scale.R g) qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ qq51) qq71) (Cash.Proof.node qq67 qq69)
   have qq73 := Cash.Proof.normSub _ _ _ _ _ qq60 (@Cash.Proof.normNeg _ _ _ qq16 _ qq6 (@Cash.Proof.cLeaf _ _ qq15 _ _ rfl)) (Cash.Proof.left1 _ _ _ _ _ qq70 qq72)
   have qq74 := @fid_seg _ A V w X Y Z _ (LT.lt.le p) (LT.lt.le q)
   have qq75 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq73 qq74
   have qq76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) qq5 qq42) rfl
   have qq77 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq39 qq41) qq50 qq76
   have qq78 := Eq.trans (@Cash.Rules.div_rule (Scale.R g) qq5 qq2 2) qq77
   have qq79 := Cash.Proof.normAdd _ _ _ _ _ qq8 qq78 (@Cash.Proof.left0 _ _ qq71 _ _ _ _ (@Cash.Proof.aj _ _ qq71 _) (@Cash.Proof.aj _ _ _ _))
   have qq80 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) qq5 qq11)
   have qq81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq80 rfl
   have qq82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq24 rfl
   have qq83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq45 rfl
   have qq84 := Cash.Proof.mulR _ _ _ _ _ _ qq82 qq83 (@Cash.Proof.aj _ _ _ _)
   let qq85 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq63
   let qq86 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq53
   let qq87 := Cash.Proof.pre t 1 qq11
   let qq88 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq87
   have qq89 := @Cash.Proof.ajs (Scale.R g) qq5 (Cash.Proof.node qq85 qq86) qq88
   have qq90 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq5 t) qq79 (Cash.Proof.mulR _ _ _ _ _ _ qq84 qq81 qq89)
   have qq91 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) qq5 qq42)
   have qq92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) qq91 rfl
   have qq93 := Cash.Proof.normMul _ _ _ _ _ qq78 (@Cash.Proof.normAtom (Scale.R g) qq5 t) qq92
   have qq94 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq5 e) (@Cash.Proof.normAtom (Scale.R g) qq5 (fid w X Z)) (@Cash.Proof.ajs _ _ _ _)
   have qq95 := @Cash.Proof.aj (Scale.R g) qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq28) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre e 1 Cash.Proof.eps))) qq86
   have qq96 := @Cash.Proof.epsL (Scale.R g) qq5 (Cash.Proof.pre e 1 Cash.Proof.eps)
   have qq97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 qq96) rfl
   have qq98 := Cash.Proof.mulR _ _ _ _ _ _ qq30 qq97 (@Cash.Proof.ajs _ _ qq69 _)
   have qq99 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) qq5 qq42)
   have qq100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq99 rfl
   have qq101 := Cash.Proof.mulR _ _ _ _ _ _ qq98 qq100 (@Cash.Proof.ajs _ _ _ _)
   have qq102 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq5 t) (Cash.Proof.normAdd _ _ _ _ _ qq94 qq93 qq95) qq101
   have qq103 := @Cash.Proof.cLeaf (Scale.R g) qq5 qq51 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   let qq104 := Cash.Proof.pre t 1 (Cash.Proof.pre e 1 Cash.Proof.eps)
   have qq105 := @Cash.Proof.cLeaf (Scale.R g) qq5 qq104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq106 := @Cash.Proof.cLeaf (Scale.R g) qq5 qq68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq107 := Cash.Proof.both _ _ _ _ _ _ _ qq105 qq106 (@Cash.Proof.azl (Scale.R g) qq5 Cash.Proof.z)
   have qq108 := Cash.Proof.both _ _ _ _ _ _ _ qq103 qq107 (@Cash.Proof.azl (Scale.R g) qq5 Cash.Proof.z)
   let qq109 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq51
   let qq110 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq104
   let qq111 := Cash.Proof.node qq86 qq110
   have qq112 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) qq5 qq86 qq110) (@Cash.Proof.aj (Scale.R g) qq5 qq85 qq111)
   let qq113 := Cash.Proof.node qq85 qq111
   let qq114 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq68
   have qq115 := Cash.Proof.right0 _ _ _ _ _ qq112 (@Cash.Proof.aj (Scale.R g) qq5 qq113 qq114)
   have qq116 := @Cash.Proof.aj (Scale.R g) qq5 (Cash.Proof.node qq109 qq88) (Cash.Proof.node qq113 qq114)
   have qq117 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) qq5 qq88 qq109) qq115 qq116
   have qq118 := Cash.Proof.normSub _ _ _ _ _ qq90 (Cash.Proof.normNeg _ _ _ qq102 qq108) qq117
   have qq120 := @Cash.Proof.cLeaf (Scale.R g) qq5 qq63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq121 := @Cash.Proof.cLeaf (Scale.R g) qq5 qq53 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have qq122 := @Cash.Proof.left0 (Scale.R g) _ qq61 qq62 qq86 Cash.Proof.z qq62 qq121 (@Cash.Proof.azl (Scale.R g) qq5 qq62)
   let qq123 := Cash.Proof.node qq62 qq110
   have qq124 := @Cash.Proof.right0 (Scale.R g) _ qq86 qq110 qq65 qq62 qq123 qq122 (@Cash.Proof.aj (Scale.R g) qq5 qq62 qq110)
   have qq125 := Cash.Proof.both _ _ _ _ _ _ _ qq120 qq124 (@Cash.Proof.azl (Scale.R g) qq5 qq123)
   have qq126 := Cash.Proof.both _ _ _ _ _ _ _ qq125 qq106 (@Cash.Proof.azr (Scale.R g) qq5 qq123)
   let qq127 := Cash.Proof.node qq71 qq88
   have qq128 := Cash.Proof.both _ _ _ _ _ _ _ qq103 (@Cash.Proof.aj (Scale.R g) qq5 qq71 qq88) (@Cash.Proof.azl (Scale.R g) qq5 qq127)
   have qq129 := Cash.Proof.both _ _ _ _ _ _ _ qq128 qq126 (@Cash.Proof.aj (Scale.R g) qq5 qq127 qq123)
   have qq130 := @Cash.Proof.cLeaf (Scale.R g) qq5 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq131 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq5 t) qq130
   have qq132 := @Cash.Proof.aj (Scale.R g) qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
   have qq133 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Scale.R g) qq5) qq131 qq132
   have qq134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) qq5 qq11) rfl
   have qq135 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq80 rfl
   have qq136 := Cash.Proof.mulL _ _ _ _ _ _ qq134 qq135 (@Cash.Proof.ajs _ _ _ _)
   have qq137 := Cash.Proof.normMul _ _ _ _ _ qq133 (@Cash.Proof.normAtom (Scale.R g) qq5 c) qq136
   have qq138 := Cash.Proof.normAdd _ _ _ _ _ qq137 (@Cash.Proof.normMul _ _ t e _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq5 t) (@Cash.Proof.normAtom (Scale.R g) qq5 e) qq97) (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _)
     (@Cash.Proof.aj _ _ _ _))
   have qq139 := @Cash.Proof.cLeaf (Scale.R g) qq5 (Cash.Proof.pre z 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq140 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq5 z) qq139
   have qq141 := Cash.Proof.normSub _ _ _ _ _ qq138 qq140 (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
   have qq142 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq141 u
   have qq143 := @Cash.Proof.cLeaf (Scale.R g) qq5 qq87 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq144 := @Cash.Proof.left1 (Scale.R g) _ qq71 qq88 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq87) Cash.Proof.z qq71 qq143 (@Cash.Proof.azr (Scale.R g) qq5 qq71)
   have qq145 := @Cash.Proof.cLeaf (Scale.R g) qq5 qq104 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq146 := @Cash.Proof.left1 (Scale.R g) _ qq62 qq110 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq104) Cash.Proof.z qq62 qq145 (@Cash.Proof.azr (Scale.R g) qq5 qq62)
   let qq147 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre z 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq11)
   have qq148 := Cash.Proof.right0 _ _ _ _ _ qq146 (@Cash.Proof.aj (Scale.R g) qq5 qq62 qq147)
   let qq149 := Cash.Proof.node qq62 qq147
   have qq150 := Cash.Proof.both _ _ _ _ _ _ _ qq144 qq148 (@Cash.Proof.aj (Scale.R g) qq5 qq71 qq149)
   have qq152 := @Cash.Proof.cLeaf (Scale.R g) qq5 qq9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq153 := @Cash.Proof.cLeaf (Scale.R g) qq5 qq15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq154 := @Cash.Proof.cLeaf (Scale.R g) qq5 qq11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq155 := Cash.Proof.both _ _ _ _ _ _ _ qq139 qq154 (@Cash.Proof.azl (Scale.R g) qq5 Cash.Proof.z)
   have qq156 := Cash.Proof.both _ _ _ _ _ _ _ qq153 qq155 (@Cash.Proof.azl (Scale.R g) qq5 Cash.Proof.z)
   have qq157 := @Cash.Proof.both (Scale.R g) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq9) qq19 qq71 qq149 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq152 qq156 (@Cash.Proof.azl (Scale.R g) qq5 Cash.Proof.z)
   have qq159 := fun (qq1 : ¬t * (c + fid w X Y + qq2 / 2) ≤ t * (e + fid w X Z + qq2 / 2 * t)) => have qq119 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq118 (@Cash.Proof.negLE _ _ _ _ qq1) :);
     have qq151 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hadd _ _ _ _ _ qq75 qq119 qq129) qq142 qq150 :); have qq158 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq22 qq151 qq157 :); (Cash.Proof.hfalse qq158 :)
   exact Classical.byContradiction qq159)

theorem unique (k : L.Best w X Z e) : Y = Z ∧ c = e := by
  have u := h.gap k.rate
  have v := k.le h.rate
  have : Y = Z := (Y.d_eq_zero Z).mp (by (set_option backward.isDefEq.respectTransparency false in
                                          have q2 := @Scale.instIsStrictOrderedRingR g
                                          let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                                          have q4 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 c) (@Cash.Proof.normAtom (Scale.R g) q3 (fid w X Y)) (@Cash.Proof.aj _ _ _ _)
                                          have q5 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 e) (@Cash.Proof.normAtom (Scale.R g) q3 (fid w X Z)) (@Cash.Proof.ajs _ _ _ _)
                                          let q6 := Cash.Proof.pre (fid w X Z) 1 Cash.Proof.eps
                                          have q7 := @Cash.Proof.cLeaf (Scale.R g) q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q8 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre e 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q9 := Cash.Proof.both _ _ _ _ _ _ _ q7 q8 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                          let q10 := Cash.Proof.pre (fid w X Y) 1 Cash.Proof.eps
                                          have q11 := @Cash.Proof.ajs (Scale.R g) q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)) (Cash.Proof.node (Cash.Proof.leaf
                                            ⟨0, 1, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre e 1 Cash.Proof.eps)))
                                          have q12 := @Cash.Proof.normSub _ q3 _ _ _ _ _ q4 (Cash.Proof.normNeg _ _ _ q5 q9) q11
                                          have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 v
                                          let q15 := Cash.Proof.pre (Pt.d Y Z) 1 Cash.Proof.eps
                                          have q16 := @Cash.Proof.cLeaf (Scale.R g) q3 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (Pt.d Y Z)) q16
                                          have q18 := @Cash.Proof.azl (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
                                          have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) q17 q18
                                          have q20 := fun (q14 : Cash.Proof.cmp Cash.Proof.Kind.gt (Pt.d Y Z) 0) => Cash.Proof.certify _ _ _ _ q19 q14
                                          have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                          have q23 := @Cash.Proof.azr (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
                                          have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (Pt.d Y Z)) q22 q23
                                          have q25 := fun (q21 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 (Pt.d Y Z)) => Cash.Proof.certify _ _ _ _ q24 q21
                                          have q27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 (@Pt.d_nonneg g A V Y Z)
                                          have q28 := @Cash.Proof.cLeaf (Scale.R g) q3 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q30 := fun (q26 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q26 q27 q28)
                                          have q32 := Cash.Proof.preB (Pt.d Y Z) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q3 Cash.Proof.eps)
                                          have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
                                          have q34 := @Cash.Proof.epsR (Scale.R g) q3 (Cash.Proof.pre (Pt.d Y Z) 2 Cash.Proof.eps)
                                          have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q34 rfl
                                          have q37 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          have q38 := @Cash.Rules.div_rule (Scale.R g) q3 (Pt.d Y Z ^ 2) 2
                                          have q39 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (Pt.d Y Z))
                                          have q40 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q3 Cash.Proof.eps) rfl
                                          have q41 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (Scale.R g) q3 2) q40
                                          have q42 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q39 q33) q41 q35
                                          have q43 := Cash.Proof.normAdd _ _ _ _ _ q4 (Eq.trans q38 q42) (@Cash.Proof.ajs _ _ _ _)
                                          have q44 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (Pt.d Y Z) 2 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                          have q45 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre c 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q46 := @Cash.Proof.cLeaf (Scale.R g) q3 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q47 := Cash.Proof.both _ _ _ _ _ _ _ q45 q46 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                          have q48 := Cash.Proof.both _ _ _ _ _ _ _ q44 q47 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                          have q49 := Cash.Proof.normSub _ _ _ _ _ q5 (Cash.Proof.normNeg _ _ _ q43 q48) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                                            (@Cash.Proof.aj _ _ _ _))
                                          have q50 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q49 u
                                          let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre e 1 Cash.Proof.eps)
                                          have q52 := Cash.Proof.right1 _ _ _ _ _ q44 (@Cash.Proof.azr (Scale.R g) q3 q51)
                                          have q53 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) q51
                                          have q54 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) q51) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                            ⟨0, 1, 0⟩ q10))
                                          have q55 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q52 q53) q54
                                          have q58 := fun (q1 : ¬Pt.d Y Z = 0) => have q31 := (Or.resolve_left (Or.imp q20 q25 (Cash.Proof.neCases _ _ _ q1)) q30 :); have q36 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _
                                            (Cash.Proof.hmul _ _ _ _ _ q31 q31 q33) (@Cash.Proof.hpos (Scale.R g) q3 (⟨1, 0, 1⟩) rfl) q35 :); have q56 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q36 q50 q55 :);
                                            have q57 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q56 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.both _ _ _ _ _ q51 _ _ _ (@Cash.Proof.cLeaf _ _ q6 _ _ rfl)
                                            (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)) q47 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q57 :)
                                          exact Classical.byContradiction q58))
  subst Z; exact ⟨rfl,by (set_option backward.isDefEq.respectTransparency false in
                          have q2 := @Scale.instIsStrictOrderedRingR g
                          let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                          have q4 := Cash.Proof.preB (Pt.d Y Y) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q3 Cash.Proof.eps)
                          have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4 rfl
                          let q7 := Cash.Proof.pre c 1 Cash.Proof.eps
                          have q8 := @Cash.Proof.cLeaf (Scale.R g) q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 c) q8
                          let q10 := Cash.Proof.pre e 1 Cash.Proof.eps
                          have q11 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                          have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 e) q9 q11
                          have q13 := fun (q6 : Cash.Proof.cmp Cash.Proof.Kind.gt c e) => Cash.Proof.certify _ _ _ _ q12 q6
                          have q15 := @Cash.Proof.cLeaf (Scale.R g) q3 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 e) q15
                          have q17 := @Cash.Proof.ajs (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
                          have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 c) q16 q17
                          have q19 := fun (q14 : Cash.Proof.cmp Cash.Proof.Kind.gt e c) => Cash.Proof.certify _ _ _ _ q18 q14
                          have q21 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 c) (@Cash.Proof.normAtom (Scale.R g) q3 (fid w X Y)) (@Cash.Proof.ajs _ _ _ _)
                          have q22 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 e) (@Cash.Proof.normAtom (Scale.R g) q3 (fid w X Y)) (@Cash.Proof.ajs _ _ _ _)
                          have q23 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (fid w X Y) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q24 := Cash.Proof.both _ _ _ _ _ _ _ q23 q15 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                          have q25 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
                          have q26 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.right0 _ _ _ _ _ _ _ q23 (@Cash.Proof.azl _ _ _)) q25
                          have q27 := Cash.Proof.normSub _ _ _ _ _ q21 (Cash.Proof.normNeg _ _ _ q22 q24) q26
                          have q28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 v
                          have q29 := @Cash.Proof.cLeaf (Scale.R g) q3 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q30 := Cash.Proof.both _ _ _ _ _ _ _ q15 q29 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                          have q32 := fun (q20 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7))) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q20 q28 q30)
                          have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q10) rfl
                          have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q7) rfl
                          have q36 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ q10) (Cash.Proof.leaf ⟨2, 0, 0⟩ q7)
                          have q38 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          have q39 := @Cash.Rules.div_rule (Scale.R g) q3 (Pt.d Y Y ^ 2) 2
                          have q40 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (Pt.d Y Y))
                          have q41 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q3 Cash.Proof.eps) rfl
                          have q42 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (Scale.R g) q3 2) q41
                          let q43 := Cash.Proof.pre (Pt.d Y Y) 2 Cash.Proof.eps
                          have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q3 q43) rfl
                          have q45 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q40 q5) q42 q44
                          have q46 := Cash.Proof.normAdd _ _ _ _ _ q21 (Eq.trans q39 q45) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                          have q47 := @Cash.Proof.cLeaf (Scale.R g) q3 q43 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                          have q48 := Cash.Proof.both _ _ _ _ _ _ _ q23 q47 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                          have q49 := Cash.Proof.both _ _ _ _ _ _ _ q48 q8 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                          have q50 := Cash.Proof.normSub _ _ _ _ _ q22 (Cash.Proof.normNeg _ _ _ q46 q49) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q23 (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.azl _ _ _))
                            (@Cash.Proof.aj _ _ _ _))
                          have q51 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q50 u
                          have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q7) rfl
                          have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q10) rfl
                          have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q43) rfl
                          have q55 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ q10) (Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
                          have q56 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q10) (Cash.Proof.leaf ⟨0, 1, 0⟩ q43)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q7)
                          have q57 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q53 q54 q55) q52 q56
                          have q58 := Cash.Proof.hmul _ _ _ _ _ q51 (@Cash.Proof.hpos (Scale.R g) q3 (⟨2, 0, 0⟩) rfl) q57
                          have q60 := @Cash.Proof.cLeaf (Scale.R g) q3 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q62 := fun (q1 : ¬c = e) => have q33 := (Or.resolve_left (Or.imp q13 q19 (Cash.Proof.neCases _ _ _ q1)) q32 :); have q37 := (Cash.Proof.hmul _ _ _ _ _ q33 (@Cash.Proof.hpos (Scale.R g) q3 (⟨2, 0, 0⟩) rfl)
                            (Cash.Proof.mulL _ _ _ _ _ _ q34 q35 q36) :); have q59 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q37 q58 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 _ _ _ _ _ _ _
                            (@Cash.Proof.cLeaf _ _ q10 _ _ rfl) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.cLeaf _ _ q7 _ _ rfl) (@Cash.Proof.azr _ _ _)) :); have q61 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                            (Cash.Proof.hsq _ _ q5) q59 q60 :); (Cash.Proof.hfalse q61 :)
                          exact Classical.byContradiction q62)⟩

theorem tr : Y.tr = w.E (fun i => (X i).tr) := by
  have u (a) : 0 ≤ a*(Y.tr - w.E (fun i => (X i).tr)) := by
    have b := h.gap (L.shift h.rate a)
    have m : Y.d (Y.shift a) ^ 2 = a^2 * V.mass := by (suffices q0 : ∀ (x y : Scale.R g), (x - (x + a)) ^ 2 = a ^ 2 * 1 from (by
                                                          set_option backward.isDefEq.respectTransparency false in
                                                          have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) Pt.pair Y Y (Pt.joint Y Y)
                                                          have q2 := @Joint.stat_mass g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) Pt.pair Y Y (Pt.joint Y Y)
                                                          have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
                                                          exact Joint.stat_eq _ (Joint.stat_d _ q1 (Joint.rep_shift _ a q1)) (Joint.stat_mul _ (a ^ 2) q2) (@Joint.last _ A V Y Y (Pt.joint Y Y) _ q5)); intro _ _); 
                                                              (set_option backward.isDefEq.respectTransparency false in
                                                               rename_i qi1 _
                                                               let q2 := (qi1 - (qi1 + a)) ^ 2
                                                               let q3 := a ^ 2 * 1
                                                               have q5 := @Scale.instIsStrictOrderedRingR g
                                                               let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
                                                               have q7 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q6 a)
                                                               have q8 := Cash.Proof.preB a _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
                                                               have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                                                               have q10 := @Cash.Proof.epsR (Scale.R g) q6 (Cash.Proof.pre a 2 Cash.Proof.eps)
                                                               have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                                               have q12 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q7 q9) (@Cash.Proof.normOne (Scale.R g) q6) q11
                                                               have q13 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q14 := @Cash.Proof.azr (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                               have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 qi1) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 a _ _ _ (@Cash.Proof.normAtom
                                                                 (Scale.R g) q6 qi1) (@Cash.Proof.normAtom (Scale.R g) q6 a) (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl)
                                                                 (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _))) (Cash.Proof.right1 _ _ _ _ _ q13 q14)
                                                               have q16 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                                                               have q17 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q15) q16
                                                               have q18 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre a 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q19 := Cash.Proof.normSub _ _ _ _ _ q12 (Cash.Proof.normNeg _ _ _ q17 q18) q18
                                                               have q20 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q19 q4
                                                               have q22 := Cash.Proof.normSub _ _ _ _ _ q17 (Cash.Proof.normNeg _ _ _ q12 q18) q18
                                                               have q23 := fun (q21 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ q22 q21
                                                               have q25 := @Cash.Proof.mzl (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                               have q26 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q6) q25
                                                               have q28 := fun (q24 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q27 := (Cash.Proof.hadd _ _ _ _ _ q24 q26 (@Cash.Proof.azl
                                                                 (Scale.R g) q6 Cash.Proof.z) :); (Cash.Proof.hfalse q27 :)
                                                               have q31 := fun (q1 : ¬q2 = q3) => have q29 := (Or.resolve_left (Or.imp q20 q23 (Cash.Proof.neCases _ _ _ q1)) q28 :); have q30 := (Cash.Proof.hadd _ _ _ _ _ q29 (@Cash.Proof.hz
                                                                 (Scale.R g) q6) (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z) :); (Cash.Proof.hfalse q30 :)
                                                               exact Classical.byContradiction q31)
    unfold fid at b
    simp only [Pt.d_shift_sq] at b
    (suffices q0 : c + (Weights.E w fun i => Pt.d Y (X i) ^ 2) / 2 + Pt.d Y (Pt.shift Y a) ^ 2 / 2 ≤ c + ((Weights.E w fun i => Pt.d Y (X i) ^ 2) + 2 * a * (Pt.tr Y - Weights.E w fun i => Pt.tr
       (X i)) + a ^ 2 * Obj.mass V) / 2 → 0 ≤ a * (Pt.tr Y - Weights.E w fun i => Pt.tr (X i)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Sums.self (Scale.R g) Scale.instFieldR Pin (Weights.E w) (Weights.instSummatorRPinE w) (fun i => Pt.d Y (X i) ^ 2) True.intro
        have q2 := @display_std (Scale.R g) Scale.instFieldR Pin (Weights.E w) (Weights.instSummatorRPinE w)
        have q3 := @Display.probability _ _ _ _ _ _ q2 (Pt.tr Y) rfl
        have q4 := @Sums.self (Scale.R g) Scale.instFieldR Pin (Weights.E w) (Weights.instSummatorRPinE w) (fun i => Pt.tr (X i)) True.intro
        have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q6 := Sums.add _ q1 (Sums.mul_left _ (2 * a) (Sums.sub _ q3 q4))
        have q7 := @Display.probability _ _ _ _ _ _ q2 (a ^ 2 * Obj.mass V) rfl
        have q8 := @congrArg₂ _ _ (Scale.R g) HDiv.hDiv _ _ _ _ (Sums.eq (Sums.add _ q6 q7)) (@Eq.refl (Scale.R g) 2)
        have q9 := @congrArg₂ _ _ (Scale.R g) HAdd.hAdd _ _ _ _ (@Eq.refl (Scale.R g) c) q8
        have q10 := @Eq.refl (Scale.R g) (c + (Weights.E w fun i => Pt.d Y (X i) ^ 2) / 2 + Pt.d Y (Pt.shift Y a) ^ 2 / 2)
        have q11 := Eq.mp (@congrArg₂ _ _ Prop LE.le _ _ _ _ q10 q9) b
        exact q0 q11); clear b; intro b)
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Scale.instIsStrictOrderedRingR g
     let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
     have q4 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q3 a)
     have q5 := Cash.Proof.preB a _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q3 Cash.Proof.eps)
     have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q5 rfl
     have q7 := @Cash.Proof.epsL (Scale.R g) q3 (Cash.Proof.pre (Obj.mass V) 1 Cash.Proof.eps)
     have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 2 q7) rfl
     have q9 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q4 q6) (@Cash.Proof.normAtom (Scale.R g) q3 (Obj.mass V)) q8
     let q10 := Cash.Proof.pre (Pt.d Y (Pt.shift Y a)) 2 Cash.Proof.eps
     have q11 := @Cash.Proof.cLeaf (Scale.R g) q3 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.powDouble _ _ _ 1 _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) (@Cash.Proof.mLeaf _ _ _ _ _ _ _ _ (@Cash.Proof.preB _ _ _ _ _ _ 1 1 (@Cash.Proof.epsL
       (Scale.R g) q3 Cash.Proof.eps)) rfl)) q11
     have q13 := Cash.Proof.normSub _ _ _ _ _ q9 q12 (@Cash.Proof.ajs _ _ _ _)
     have q14 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q13 m
     have q15 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q10) rfl
     let q16 := Cash.Proof.pre a 2 (Cash.Proof.pre (Obj.mass V) 1 Cash.Proof.eps)
     have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q16) rfl
     have q18 := Cash.Proof.mulL _ _ _ _ _ _ q15 q17 (@Cash.Proof.aj _ _ _ _)
     have q19 := @Cash.Proof.epsL (Scale.R g) q3 (Cash.Proof.pre a 1 Cash.Proof.eps)
     have q20 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q19 rfl
     have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q3 2) (@Cash.Proof.normAtom (Scale.R g) q3 a) q20
     let q22 := Cash.Proof.pre (Pt.tr Y) 1 Cash.Proof.eps
     have q23 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q3 q22)
     have q24 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q23 rfl
     let q25 := Cash.Proof.pre (Weights.E w fun i => Pt.tr (X i)) 1 Cash.Proof.eps
     have q26 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q3 q25)
     have q27 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q26 rfl
     let q28 := Cash.Proof.pre a 1 q25
     let q29 := Cash.Proof.leaf ⟨0, 2, 0⟩ q28
     let q30 := Cash.Proof.pre a 1 q22
     let q31 := Cash.Proof.leaf ⟨2, 0, 0⟩ q30
     have q32 := Cash.Proof.mulR _ _ _ _ _ _ q27 q24 (@Cash.Proof.ajs (Scale.R g) q3 q29 q31)
     have q33 := Cash.Proof.normMul _ _ _ _ _ q21 (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.ajs _ _ _ _)) q32
     have q34 := @Cash.Proof.normAtom (Scale.R g) q3 (Weights.E w fun i => Pt.d Y (X i) ^ 2)
     let q35 := Cash.Proof.pre (Weights.E w fun i => Pt.d Y (X i) ^ 2) 1 Cash.Proof.eps
     let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
     have q37 := @Cash.Proof.aj (Scale.R g) q3 q31 (Cash.Proof.node q29 q36)
     have q38 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q3 q36 q29) q37
     have q39 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q34 q33 q38) q9 (@Cash.Proof.left0 _ _ q31 _ _ _ _ (@Cash.Proof.ajs _ _ q31 _) (@Cash.Proof.aj _ _ _ _))
     have q40 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q3 Cash.Proof.eps) rfl
     have q41 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (Scale.R g) q3 2) q40
     have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q3 q16) rfl
     have q43 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q30) rfl
     have q44 := Cash.Proof.mulL _ _ _ _ _ _ q42 q43 (@Cash.Proof.aj _ _ _ _)
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q28) (@Eq.refl Bool true)
     have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q3 q35) (@Eq.refl Bool true)
     let q47 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
     let q48 := Cash.Proof.leaf ⟨1, 0, 1⟩ q35
     have q49 := Cash.Proof.mulL _ _ _ _ _ _ q45 q46 (@Cash.Proof.aj (Scale.R g) q3 q47 q48)
     let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
     let q51 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q16) q50
     have q52 := @Cash.Proof.aj (Scale.R g) q3 q51 (Cash.Proof.node q47 q48)
     have q53 := Cash.Proof.normMul _ _ _ _ _ q39 q41 (Cash.Proof.mulL _ _ _ _ _ _ q44 q49 q52)
     have q54 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 c) (Eq.trans (@Cash.Rules.div_rule _ _ _ _) q53) (@Cash.Proof.right1 _ _ q51 _ _ _ _ (@Cash.Proof.right1 _ _ q47 q48 _ _ _ (@Cash.Proof.aj _ _ _ q48)
       (@Cash.Proof.aj _ _ q47 _)) (@Cash.Proof.aj _ _ q51 _))
     have q55 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q56 := @Cash.Rules.div_rule (Scale.R g) q3 (Pt.d Y (Pt.shift Y a) ^ 2) 2
     have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q3 q10) rfl
     have q58 := Cash.Proof.preB (Pt.d Y (Pt.shift Y a)) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q3 Cash.Proof.eps)
     have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
     have q60 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) q59
     have q61 := Eq.trans q56 (Cash.Proof.normMul _ _ _ _ _ q60 q41 q57)
     have q62 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd _ _ c _ _ q48 _ (@Cash.Proof.normAtom (Scale.R g) q3 c) (@Eq.trans _ _ _ q48 (@Cash.Rules.div_rule _ _ _ _) (@Cash.Proof.normMul _ _ _ _ q36 _ q48 q34 q41 q46))
       (@Cash.Proof.aj _ _ _ q48)) q61 (@Cash.Proof.ajs _ _ _ _)
     have q63 := @Cash.Proof.cLeaf (Scale.R g) q3 q10 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     let q64 := Cash.Proof.pre c 1 Cash.Proof.eps
     have q65 := @Cash.Proof.cLeaf (Scale.R g) q3 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q66 := @Cash.Proof.cLeaf (Scale.R g) q3 q35 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     let q67 := Cash.Proof.leaf ⟨0, 1, 1⟩ q35
     have q68 := @Cash.Proof.both (Scale.R g) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q64) q48 (Cash.Proof.leaf ⟨0, 1, 0⟩ q64) q67 Cash.Proof.z Cash.Proof.z Cash.Proof.z q65 q66 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
     have q69 := Cash.Proof.both _ _ _ _ _ _ _ q63 q68 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
     have q70 := @Cash.Proof.left1 (Scale.R g) _ q47 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q64) q48) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q64) q67) Cash.Proof.z q47 q68 (@Cash.Proof.azr (Scale.R g) q3 q47)
     have q71 := Cash.Proof.left1 _ _ _ _ _ q70 (@Cash.Proof.aj (Scale.R g) q3 q51 q47)
     have q72 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 1⟩ q10) (Cash.Proof.node q51 q47)
     have q73 := Cash.Proof.normSub _ _ _ _ _ q54 (Cash.Proof.normNeg _ _ _ q62 q69) (Cash.Proof.right1 _ _ _ _ _ q71 q72)
     have q74 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q73 b
     have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q10) rfl
     have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q28) rfl
     have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q16) rfl
     have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q30) rfl
     have q79 := Cash.Proof.mulL _ _ _ _ _ _ q77 q78 (@Cash.Proof.aj _ _ _ q31)
     let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
     let q81 := Cash.Proof.node q80 q31
     have q82 := Cash.Proof.mulL _ _ _ _ _ _ q79 q76 (@Cash.Proof.aj (Scale.R g) q3 q81 q29)
     let q83 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
     have q84 := @Cash.Proof.aj (Scale.R g) q3 q83 (Cash.Proof.node q81 q29)
     have q85 := Cash.Proof.hmul _ _ _ _ _ q74 (@Cash.Proof.hpos (Scale.R g) q3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q75 q82 q84)
     have q86 := @Cash.Proof.normAtom (Scale.R g) q3 (Weights.E w fun i => Pt.tr (X i))
     have q87 := @Cash.Proof.cLeaf (Scale.R g) q3 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q88 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
     have q89 := @Cash.Proof.ajs (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q22) q88
     have q90 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (Pt.tr Y)) (Cash.Proof.normNeg _ _ _ q86 q87) q89
     have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q26 rfl
     have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
     have q93 := @Cash.Proof.mulR (Scale.R g) _ q88 (Cash.Proof.leaf ⟨1, 0, 0⟩ q22) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) q47 q50 (Cash.Proof.node q50 q47) q91 q92 (@Cash.Proof.ajs (Scale.R g) q3 q47 q50)
     have q94 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 a) q90 q93
     have q95 := @Cash.Proof.cLeaf (Scale.R g) q3 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q96 := @Cash.Proof.cLeaf (Scale.R g) q3 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q97 := @Cash.Proof.both (Scale.R g) _ q50 q47 (Cash.Proof.leaf ⟨0, 1, 0⟩ q30) (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) Cash.Proof.z Cash.Proof.z Cash.Proof.z q95 q96 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
     have q98 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) (Cash.Proof.normNeg _ _ _ q94 q97) (@Cash.Proof.azl _ _ _)
     have q100 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q30) rfl
     have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q28) rfl
     let q102 := Cash.Proof.leaf ⟨0, 2, 0⟩ q30
     have q103 := @Cash.Proof.aj (Scale.R g) q3 q102 (Cash.Proof.leaf ⟨2, 0, 0⟩ q28)
     have q105 := @Cash.Proof.cLeaf (Scale.R g) q3 q30 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q106 := @Cash.Proof.left1 (Scale.R g) _ q80 q31 q102 Cash.Proof.z q80 q105 (@Cash.Proof.azr (Scale.R g) q3 q80)
     have q107 := @Cash.Proof.cLeaf (Scale.R g) q3 q28 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q108 := @Cash.Proof.both (Scale.R g) _ q81 q29 q102 (Cash.Proof.leaf ⟨2, 0, 0⟩ q28) q80 Cash.Proof.z q80 q106 q107 (@Cash.Proof.azr (Scale.R g) q3 q80)
     have q109 := Cash.Proof.left1 _ _ _ _ _ q108 (@Cash.Proof.aj (Scale.R g) q3 q83 q80)
     have q112 := fun (q1 : ¬0 ≤ a * (Pt.tr Y - Weights.E w fun i => Pt.tr (X i))) => have q99 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q98 (@Cash.Proof.negLE _ _ _ _ q1) :); have q104 := (Cash.Proof.hmul _ _ _ _ _ q99
       (@Cash.Proof.hpos (Scale.R g) q3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q100 q101 q103) :); have q110 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q85 q104 q109 :);
       have q111 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q14 q18) q110 (@Cash.Proof.both _ _ _ _ q83 q80 _ _ _ q11 (@Cash.Proof.cLeaf _ _ q16 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl
       (Scale.R g) q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q111 :)
     exact Classical.byContradiction q112)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Weights.E w fun i => Pt.tr (X i)
   have q3 := @Scale.instIsStrictOrderedRingR g
   let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
   have q5 := @Cash.Proof.cLeaf (Scale.R g) q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne (Scale.R g) q4) q5
   let q7 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q8 := @Cash.Proof.cLeaf (Scale.R g) q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 q2) q8
   let q10 := Cash.Proof.pre (Pt.tr Y) 1 Cash.Proof.eps
   let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
   have q12 := @Cash.Proof.ajs (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) q11
   have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (Pt.tr Y)) q9 q12
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q4 q7) rfl
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Scale.R g) q4 q10) rfl
   have q16 := Cash.Proof.mulR _ _ _ _ _ _ q14 q15 (@Cash.Proof.aj _ _ _ _)
   have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q4) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q18 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q6 q13 q16) q17 (@Cash.Proof.azr _ _ _)
   have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 (u (-1))
   have q21 := @Cash.Proof.cLeaf (Scale.R g) q4 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (Pt.tr Y)) q21
   have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 q2) q22 (@Cash.Proof.aj _ _ _ _)
   have q24 := fun (q20 : Cash.Proof.cmp Cash.Proof.Kind.gt (Pt.tr Y) q2) => Cash.Proof.certify _ _ _ _ q23 q20
   have q26 := fun (q25 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 (Pt.tr Y)) => Cash.Proof.certify _ _ _ _ q13 q25
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Scale.R g) q4 q7) rfl
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q4 q10) rfl
   have q30 := @Cash.Proof.aj (Scale.R g) q4 q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
   have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne (Scale.R g) q4) q13 (Cash.Proof.mulR _ _ _ _ _ _ q28 q29 q30)
   have q32 := @Cash.Proof.azr (Scale.R g) q4 (Cash.Proof.node q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10))
   have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q31 q17 q32) (u 1)
   have q34 := Cash.Proof.heq _ _ q19 q33 (@Cash.Proof.both _ _ _ _ q11 _ _ _ _ q8 (@Cash.Proof.cLeaf _ _ q10 _ _ rfl) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z))
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q7) rfl
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q10) rfl
   have q37 := Cash.Proof.heqMul _ _ _ q34 (Cash.Proof.mulL _ _ _ _ _ _ q35 q36 q30)
   have q39 := fun (q27 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10))) => have q38 := (Cash.Proof.hadd _ _ _ _ _ q27 q37 (@Cash.Proof.both _ _ _ _ q11 _ _ _ _ q8
     (@Cash.Proof.cLeaf _ _ q10 _ _ rfl) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q38 :)
   have q42 := fun (q1 : ¬Pt.tr Y = q2) => have q40 := (Or.resolve_left (Or.imp q24 q26 (Cash.Proof.neCases _ _ _ q1)) q39 :); have q41 := (Cash.Proof.hadd _ _ _ _ _ q19 q40 (@Cash.Proof.both _ _ _ _ q11 _ _ _ _ q8
     (@Cash.Proof.cLeaf _ _ q10 _ _ rfl) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q41 :)
   exact Classical.byContradiction q42)

theorem d (k : L.Best w X' Z e) : Y.d Z ≤ w.E (fun i => (X i).d (X' i)) := by
  have u : fid w X' Y + fid w X Z ≤ fid w X Y + fid w X' Z +
      Y.d Z * w.E (fun i => (X i).d (X' i)) := by
    unfold fid; (suffices q0 : ∀ (i : Pin), Pt.d Y (X' i) ^ 2 / 2 + Pt.d Z (X i) ^ 2 / 2 ≤ Pt.d Y (X i) ^ 2 / 2 + Pt.d Z (X' i) ^ 2 / 2 + Pt.d Y Z * Pt.d (X i) (X' i) from (by
                    set_option backward.isDefEq.respectTransparency false in
                    have q1 := @Sums.self (Scale.R g) Scale.instFieldR Pin (Weights.E w) (Weights.instSummatorRPinE w) (fun i => Pt.d (X i) (X' i)) True.intro
                    have q2 := @Sums.self (Scale.R g) Scale.instFieldR Pin (Weights.E w) (Weights.instSummatorRPinE w) (fun i => Pt.d Y (X i) ^ 2) True.intro
                    have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    have q4 := @Sums.self (Scale.R g) Scale.instFieldR Pin (Weights.E w) (Weights.instSummatorRPinE w) (fun i => Pt.d Z (X' i) ^ 2) True.intro
                    have q5 := Sums.add _ (Sums.add _ (Sums.div _ 2 q2) (Sums.div _ 2 q4)) (Sums.mul_left _ (Pt.d Y Z) q1)
                    exact @Sums.pointwise _ _ _ _ _ _ false (Weights.instAscendRPinELeFalse w) _ _ _ _ (@Sums.add _ _ _ _ _ _ _ _ _ (@Sums.div _ _ _ _ _ _ _ _ (@Sums.self _ _ _ _ _ _ True.intro)) (@Sums.div _ _ _ _ _ _ _ _
                      (@Sums.self _ _ _ _ _ _ True.intro))) q5 True.intro q0)); intro i; 
                                    (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     have q3 := @Scale.instIsStrictOrderedRingR g
                                     let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
                                     have q5 := @Cash.Proof.normAtom (Scale.R g) q4 (Pt.d Y (X i))
                                     have q6 := Cash.Proof.preB (Pt.d Y (X i)) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
                                     have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
                                     have q8 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q5) q7
                                     have q9 := @Cash.Proof.normAtom (Scale.R g) q4 (Pt.d Z (X' i))
                                     have q10 := Cash.Proof.preB (Pt.d Z (X' i)) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
                                     have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                     have q12 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q9) q11
                                     let q13 := Cash.Proof.pre (Pt.d Y (X i)) 2 Cash.Proof.eps
                                     let q14 := Cash.Proof.pre (Pt.d Z (X' i)) 2 Cash.Proof.eps
                                     have q15 := @Cash.Proof.ajs (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) (Cash.Proof.leaf ⟨1, 0, 0⟩ q14)
                                     have q16 := @Cash.Proof.epsL (Scale.R g) q4 (Cash.Proof.pre (Pt.d Y Z) 1 Cash.Proof.eps)
                                     have q17 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q16 rfl
                                     have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q4 2) (@Cash.Proof.normAtom (Scale.R g) q4 (Pt.d Y Z)) q17
                                     have q19 := @Cash.Proof.normAtom (Scale.R g) q4 (Pt.d (X i) (X' i))
                                     have q20 := @Cash.Proof.epsL (Scale.R g) q4 (Cash.Proof.pre (Pt.d (X i) (X' i)) 1 Cash.Proof.eps)
                                     have q21 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL (Pt.d Y Z) _ _ _ 1 q20) rfl
                                     have q22 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q8 q12 q15) (Cash.Proof.normMul _ _ _ _ _ q18 q19 q21) (@Cash.Proof.aj _ _ _ _)
                                     have q23 := @Cash.Proof.normAtom (Scale.R g) q4 (Pt.d Y (X' i))
                                     have q24 := Cash.Proof.preB (Pt.d Y (X' i)) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
                                     have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
                                     have q26 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q23) q25
                                     have q27 := @Cash.Proof.normAtom (Scale.R g) q4 (Pt.d Z (X i))
                                     have q28 := Cash.Proof.preB (Pt.d Z (X i)) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
                                     have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                     have q30 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q27) q29
                                     let q31 := Cash.Proof.pre (Pt.d Y (X' i)) 2 Cash.Proof.eps
                                     let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q31
                                     let q33 := Cash.Proof.pre (Pt.d Z (X i)) 2 Cash.Proof.eps
                                     let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
                                     have q35 := Cash.Proof.normAdd _ _ _ _ _ q26 q30 (@Cash.Proof.ajs (Scale.R g) q4 q32 q34)
                                     have q36 := @Cash.Proof.cLeaf (Scale.R g) q4 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q37 := @Cash.Proof.cLeaf (Scale.R g) q4 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q38 := Cash.Proof.both _ _ _ _ _ _ _ q36 q37 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                     have q39 := Cash.Proof.normSub _ _ _ _ _ q22 (Cash.Proof.normNeg _ _ _ q35 q38) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _)
                                       (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
                                     have q40 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q39 (@Pt.d_quad g A V Y Z (X i) (X' i))
                                     have q41 := @Cash.Rules.div_rule (Scale.R g) q4 (Pt.d Y (X' i) ^ 2) 2
                                     have q42 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps) rfl
                                     have q43 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (Scale.R g) q4 2) q42
                                     have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q4 q31) rfl
                                     have q45 := Eq.trans q41 (Cash.Proof.normMul _ _ _ _ _ q26 q43 q44)
                                     have q46 := @Cash.Rules.div_rule (Scale.R g) q4 (Pt.d Z (X i) ^ 2) 2
                                     have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q4 q33) rfl
                                     have q48 := Eq.trans q46 (Cash.Proof.normMul _ _ _ _ _ q30 q43 q47)
                                     have q49 := @Cash.Proof.ajs (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 1⟩ q31) (Cash.Proof.leaf ⟨1, 0, 1⟩ q33)
                                     have q50 := @Cash.Rules.div_rule (Scale.R g) q4 (Pt.d Y (X i) ^ 2) 2
                                     have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q4 q13) rfl
                                     have q52 := Eq.trans q50 (Cash.Proof.normMul _ _ _ _ _ q8 q43 q51)
                                     have q53 := @Cash.Rules.div_rule (Scale.R g) q4 (Pt.d Z (X' i) ^ 2) 2
                                     have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q4 q14) rfl
                                     have q55 := Eq.trans q53 (Cash.Proof.normMul _ _ _ _ _ q12 q43 q54)
                                     have q56 := @Cash.Proof.ajs (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 1⟩ q13) (Cash.Proof.leaf ⟨1, 0, 1⟩ q14)
                                     have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Pt.d Y Z) _ _ _ 1 q20) rfl
                                     have q58 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (Pt.d Y Z)) q19 q57
                                     let q59 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q14) (Cash.Proof.leaf ⟨1, 0, 1⟩ q13)
                                     let q60 := Cash.Proof.pre (Pt.d Y Z) 1 (Cash.Proof.pre (Pt.d (X i) (X' i)) 1 Cash.Proof.eps)
                                     let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
                                     have q62 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q52 q55 q56) q58 (@Cash.Proof.aj (Scale.R g) q4 q59 q61)
                                     have q63 := @Cash.Proof.cLeaf (Scale.R g) q4 q14 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                     have q64 := @Cash.Proof.cLeaf (Scale.R g) q4 q13 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                     have q65 := Cash.Proof.both _ _ _ _ _ _ _ q63 q64 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                     have q66 := @Cash.Proof.cLeaf (Scale.R g) q4 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q67 := @Cash.Proof.both (Scale.R g) _ q59 q61 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q14) (Cash.Proof.leaf ⟨0, 1, 1⟩ q13)) (Cash.Proof.leaf
                                       ⟨0, 1, 0⟩ q60) Cash.Proof.z Cash.Proof.z Cash.Proof.z q65 q66 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                     have q68 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q45 q48 q49) (Cash.Proof.normNeg _ _ _ q62 q67) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.both _ _ _ _ _ _ _ _ _
                                       (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
                                     have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q60) (@Eq.refl Bool true)
                                     have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q33) rfl
                                     have q72 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q14) rfl
                                     have q73 := @Cash.Proof.aj (Scale.R g) q4 q34 (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
                                     have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q13) rfl
                                     have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q31) rfl
                                     have q76 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13) q32
                                     let q77 := Cash.Proof.node q34 (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
                                     let q78 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q13) q32
                                     have q79 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q71 q72 q73) (Cash.Proof.mulL _ _ _ _ _ _ q74 q75 q76) (@Cash.Proof.aj (Scale.R g) q4 q77 q78)
                                     have q80 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node q77 q78) (Cash.Proof.leaf ⟨0, 2, 0⟩ q60)
                                     have q82 := @Cash.Proof.cLeaf (Scale.R g) q4 q60 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                     have q83 := @Cash.Proof.cLeaf (Scale.R g) q4 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q84 := @Cash.Proof.cLeaf (Scale.R g) q4 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q85 := Cash.Proof.both _ _ _ _ _ _ _ q83 q84 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                     have q86 := @Cash.Proof.cLeaf (Scale.R g) q4 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q87 := @Cash.Proof.cLeaf (Scale.R g) q4 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q88 := Cash.Proof.both _ _ _ _ _ _ _ q86 q87 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                     have q89 := Cash.Proof.both _ _ _ _ _ _ _ q85 q88 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                     have q90 := Cash.Proof.both _ _ _ _ _ _ _ q89 q82 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                     have q92 := fun (q1 : ¬Pt.d Y (X' i) ^ 2 / 2 + Pt.d Z (X i) ^ 2 / 2 ≤ Pt.d Y (X i) ^ 2 / 2 + Pt.d Z (X' i) ^ 2 / 2 + Pt.d Y Z * Pt.d (X i) (X' i)) =>
                                       have q69 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q68 (@Cash.Proof.negLE _ _ _ _ q1) :); have q81 := (Cash.Proof.hmul _ _ _ _ _ q69 (@Cash.Proof.hpos (Scale.R g) q4 (⟨2, 0, 0⟩) rfl)
                                       (Cash.Proof.mulL _ _ _ _ _ _ q79 q70 q80) :); have q91 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q40 q81 q90 :); (Cash.Proof.hfalse q91 :)
                                     exact Classical.byContradiction q92)
  have v := k.gap h.rate
  rw [Z.d_comm Y] at v
  have nn : 0 ≤ w.E (fun i => (X i).d (X' i)) := by (suffices q0 : ∀ (i : Pin), 0 ≤ Pt.d (X i) (X' i) from (by
                                                        set_option backward.isDefEq.respectTransparency false in
                                                        have q1 := @display_std (Scale.R g) Scale.instFieldR Pin (Weights.E w) (Weights.instSummatorRPinE w)
                                                        have q2 := @Sums.self (Scale.R g) Scale.instFieldR Pin (Weights.E w) (Weights.instSummatorRPinE w) (fun i => Pt.d (X i) (X' i)) True.intro
                                                        exact @Sums.pointwise _ _ _ _ _ _ false (Weights.instAscendRPinELeFalse w) _ _ _ _ (@Display.probability _ _ _ _ _ _ q1 0 rfl) q2 True.intro q0)); intro; 
                                                                      (set_option backward.isDefEq.respectTransparency false in
                                                                       rename_i qi1
                                                                       have q2 := @Scale.instIsStrictOrderedRingR g
                                                                       let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                                                                       have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _
                                                                         (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) (@Pt.d_nonneg g A V (X qi1) (X' qi1))
                                                                       have q5 := @Cash.Proof.normAtom (Scale.R g) q3 (Pt.d (X qi1) (X' qi1))
                                                                       have q6 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (Pt.d (X qi1) (X' qi1)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q7 := @Cash.Proof.azl (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Pt.d (X qi1) (X' qi1)) 1 Cash.Proof.eps))
                                                                       have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) (Cash.Proof.normNeg _ _ _ q5 q6) q7
                                                                       have q11 := fun (q1 : ¬0 ≤ Pt.d (X qi1) (X' qi1)) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q8 (Cash.Proof.negLE _ _ _ q1) :);
                                                                         (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q4 q9 q6) :)
                                                                       exact Classical.byContradiction q11)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Weights.E w fun i => Pt.d (X i) (X' i)
   have q3 := @Scale.instIsStrictOrderedRingR g
   let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
   have q5 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 q2) q5
   have q7 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Pt.d Y Z) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
   have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (Pt.d Y Z)) q6 q7
   have q10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q2 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 q2) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _))
     (@Cash.Proof.azr _ _ _)) nn
   have q12 := Cash.Proof.preB (Pt.d Y Z) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
   have q14 := @Cash.Proof.epsR (Scale.R g) q4 (Cash.Proof.pre (Pt.d Y Z) 1 Cash.Proof.eps)
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q14) rfl
   let q16 := Cash.Proof.pre (Pt.d Y Z) 2 Cash.Proof.eps
   let q17 := Cash.Proof.pre q2 1 (Cash.Proof.pre (Pt.d Y Z) 1 Cash.Proof.eps)
   have q18 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
   have q20 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (fid w X Y)) (@Cash.Proof.normAtom (Scale.R g) q4 (fid w X' Z)) (@Cash.Proof.ajs _ _ _ _)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q14) rfl
   have q22 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (Pt.d Y Z)) (@Cash.Proof.normAtom (Scale.R g) q4 q2) q21
   let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (fid w X Y) 1 Cash.Proof.eps)
   let q24 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (fid w X' Z) 1 Cash.Proof.eps)) q23
   let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
   have q26 := Cash.Proof.normAdd _ _ _ _ _ q20 q22 (@Cash.Proof.ajs (Scale.R g) q4 q24 q25)
   have q27 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (fid w X' Y)) (@Cash.Proof.normAtom (Scale.R g) q4 (fid w X Z)) (@Cash.Proof.ajs _ _ _ _)
   let q28 := Cash.Proof.pre (fid w X Z) 1 Cash.Proof.eps
   have q29 := @Cash.Proof.cLeaf (Scale.R g) q4 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q30 := Cash.Proof.pre (fid w X' Y) 1 Cash.Proof.eps
   have q31 := @Cash.Proof.cLeaf (Scale.R g) q4 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q32 := Cash.Proof.both _ _ _ _ _ _ _ q29 q31 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q33 := @Cash.Proof.ajs (Scale.R g) q4 q25 (Cash.Proof.leaf ⟨0, 1, 0⟩ q30)
   let q34 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q30) q25
   have q35 := Cash.Proof.left0 _ _ _ _ _ q33 (@Cash.Proof.aj (Scale.R g) q4 q34 q24)
   let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
   have q37 := @Cash.Proof.aj (Scale.R g) q4 q36 (Cash.Proof.node q34 q24)
   have q38 := Cash.Proof.normSub _ _ _ _ _ q26 (Cash.Proof.normNeg _ _ _ q27 q32) (Cash.Proof.right1 _ _ _ _ _ q35 q37)
   have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q38 u
   have q40 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q41 := @Cash.Rules.div_rule (Scale.R g) q4 (Pt.d Y Z ^ 2) 2
   have q42 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (Pt.d Y Z))
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps) rfl
   have q44 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (Scale.R g) q4 2) q43
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q4 q16) rfl
   have q46 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q42 q13) q44 q45
   have q47 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd _ _ e _ _ _ _ (@Cash.Proof.normAtom _ _ e) (@Cash.Proof.normAtom (Scale.R g) q4 (fid w X' Z)) (@Cash.Proof.ajs _ _ _ _)) (Eq.trans q41 q46) (@Cash.Proof.ajs _ _ _ _)
   have q48 := @Cash.Proof.cLeaf (Scale.R g) q4 q16 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q49 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre (fid w X' Z) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q50 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre e 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q51 := Cash.Proof.both _ _ _ _ _ _ _ q49 q50 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q52 := Cash.Proof.both _ _ _ _ _ _ _ q48 q51 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ c _ _ _ _ (@Cash.Proof.normAtom _ _ c) (@Cash.Proof.normAtom (Scale.R g) q4 (fid w X' Y)) (@Cash.Proof.aj _ _ _ _)) (Cash.Proof.normNeg _ _ _ q47 q52)
     (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q54 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q53 v
   let q55 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q16) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps))
   have q56 := @Cash.Proof.cLeaf (Scale.R g) q4 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q57 := @Cash.Proof.left0 (Scale.R g) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q30) q25 (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) Cash.Proof.z q25 q56 (@Cash.Proof.azl (Scale.R g) q4 q25)
   have q58 := @Cash.Proof.aj (Scale.R g) q4 q23 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre e 1 Cash.Proof.eps))
   let q59 := Cash.Proof.node q23 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre e 1 Cash.Proof.eps))
   have q60 := Cash.Proof.both _ _ _ _ _ _ _ q49 q58 (@Cash.Proof.azl (Scale.R g) q4 q59)
   have q61 := Cash.Proof.both _ _ _ _ _ _ _ q57 q60 (@Cash.Proof.aj (Scale.R g) q4 q25 q59)
   have q62 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node q55 q36) (Cash.Proof.node q25 q59)
   have q63 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q4 q36 q55) q61 q62
   have q64 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd _ _ c _ _ q23 _ (@Cash.Proof.normAtom _ _ c) (@Cash.Proof.normAtom (Scale.R g) q4 (fid w X Y)) (@Cash.Proof.aj _ _ _ q23)) (Eq.trans q41 q46)
     (@Cash.Proof.left0 _ _ _ q23 _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ q23))
   have q65 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre c 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q66 := Cash.Proof.both _ _ _ _ _ _ _ q48 q65 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q67 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre (fid w X Y) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q68 := Cash.Proof.both _ _ _ _ _ _ _ q66 q67 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q69 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ e _ _ _ _ (@Cash.Proof.normAtom _ _ e) (@Cash.Proof.normAtom (Scale.R g) q4 (fid w X Z)) (@Cash.Proof.ajs _ _ _ _)) (Cash.Proof.normNeg _ _ _ q64 q68)
     (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q70 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q69 (gap h (rate k))
   have q71 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16) q25
   have q72 := @Cash.Proof.aLeaf (Scale.R g) q4 q16 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
   have q73 := @Cash.Proof.azr (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
   have q74 := @Cash.Proof.cLeaf (Scale.R g) q4 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q75 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q72 q65 q73) q74 q73
   have q76 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre e 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q77 := Cash.Proof.both _ _ _ _ _ _ _ q67 q76 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q78 := Cash.Proof.left1 _ _ _ _ _ q77 (@Cash.Proof.azr (Scale.R g) q4 q25)
   have q79 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hadd _ _ _ _ _ q39 q54 q63) q70 (Cash.Proof.both _ _ _ _ _ _ _ q75 q78 q71)
   have q81 := fun (q1 : ¬Pt.d Y Z ≤ q2) => have q9 := (@Cash.Proof.certify _ q4 Cash.Proof.Kind.gt _ _ _ q8 (Cash.Proof.negLE _ _ _ q1) :); have q11 := (Cash.Proof.hadd _ _ _ _ _ q9 q10 (@Cash.Proof.left1 _ _ _ _ _ _ _
     (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ _)) :); have q19 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q11 q9 (Cash.Proof.mulR _ _ _ _ _ _ q13 q15 q18) :);
     have q80 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q19 q79 (@Cash.Proof.both _ _ _ _ _ q25 _ _ _ (@Cash.Proof.cLeaf _ _ q16 _ _ rfl) (@Cash.Proof.cLeaf _ _ q17 _ _ rfl) (@Cash.Proof.azl
     (Scale.R g) q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q80 :)
   exact Classical.byContradiction q81)

theorem mono (k : L.Best w X' Z e) (m : ∀ i, X i ≤ X' i) : Y ≤ Z := by
  obtain ⟨s,t,r,l,u⟩ := L.sort h.rate k.rate
  have v : fid w X (Y ⊓ Z) + fid w X' (Y ⊔ Z) ≤ fid w X Y + fid w X' Z := by
    unfold fid; (suffices q0 : ∀ (i : Pin), Pt.d (Y ⊓ Z) (X i) ^ 2 / 2 + Pt.d (Y ⊔ Z) (X' i) ^ 2 / 2 ≤ Pt.d Y (X i) ^ 2 / 2 + Pt.d Z (X' i) ^ 2 / 2 from (by
                    set_option backward.isDefEq.respectTransparency false in
                    exact @Sums.pointwise _ _ _ _ _ _ false (Weights.instAscendRPinELeFalse w) _ _ _ _ (@Sums.add _ _ _ _ _ _ _ _ _ (@Sums.div _ _ _ _ _ _ _ _ (@Sums.self _ _ _ _ _ _ True.intro)) (@Sums.div _ _ _ _ _ _ _ _
                      (@Sums.self _ _ _ _ _ _ True.intro))) (@Sums.add _ _ _ _ _ _ _ _ _ (@Sums.div _ _ _ _ _ _ _ _ (@Sums.self _ _ _ _ _ _ True.intro)) (@Sums.div _ _ _ _ _ _ _ _
                      (@Sums.self _ _ _ _ _ _ True.intro))) True.intro q0)); intro i
    have b := Y.d_sort Z (X i) (X' i)
    rw [inf_eq_left.mpr (m i),sup_eq_right.mpr (m i)] at b
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Pt.d (Y ⊓ Z) (X i)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 := Pt.d (Y ⊔ Z) (X' i)
     have q5 := @Scale.instIsStrictOrderedRingR g
     let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
     have q7 := @Cash.Proof.normAtom (Scale.R g) q6 (Pt.d Y (X i))
     have q8 := Cash.Proof.preB (Pt.d Y (X i)) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
     have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
     have q10 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q7) q9
     have q11 := @Cash.Proof.normAtom (Scale.R g) q6 (Pt.d Z (X' i))
     have q12 := Cash.Proof.preB (Pt.d Z (X' i)) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
     have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
     have q14 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q11) q13
     let q15 := Cash.Proof.pre (Pt.d Y (X i)) 2 Cash.Proof.eps
     let q16 := Cash.Proof.pre (Pt.d Z (X' i)) 2 Cash.Proof.eps
     have q17 := @Cash.Proof.ajs (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (Cash.Proof.leaf ⟨1, 0, 0⟩ q16)
     have q18 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
     have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
     have q20 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ q2 _ (@Cash.Proof.normAtom _ _ q2)) q19
     have q21 := Cash.Proof.preB q4 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
     have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
     have q23 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ q4 _ (@Cash.Proof.normAtom _ _ q4)) q22
     let q24 := Cash.Proof.pre q2 2 Cash.Proof.eps
     let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
     let q26 := Cash.Proof.pre q4 2 Cash.Proof.eps
     let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
     have q28 := Cash.Proof.normAdd _ _ _ _ _ q20 q23 (@Cash.Proof.aj (Scale.R g) q6 q25 q27)
     have q29 := @Cash.Proof.cLeaf (Scale.R g) q6 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q30 := @Cash.Proof.cLeaf (Scale.R g) q6 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q31 := Cash.Proof.both _ _ _ _ _ _ _ q29 q30 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
     have q32 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q10 q14 q17) (Cash.Proof.normNeg _ _ _ q28 q31) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
     have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 b
     have q34 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps) rfl
     have q35 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (Scale.R g) q6 2) q34
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q24) rfl
     have q37 := Eq.trans (@Cash.Rules.div_rule (Scale.R g) q6 (q2 ^ 2) 2) (Cash.Proof.normMul _ _ _ _ _ q20 q35 q36)
     have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q26) rfl
     have q39 := Eq.trans (@Cash.Rules.div_rule (Scale.R g) q6 (q4 ^ 2) 2) (Cash.Proof.normMul _ _ _ _ _ q23 q35 q38)
     have q40 := Cash.Proof.normAdd _ _ _ _ _ q37 q39 (@Cash.Proof.aj _ _ _ _)
     have q41 := @Cash.Rules.div_rule (Scale.R g) q6 (Pt.d Y (X i) ^ 2) 2
     have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q15) rfl
     have q43 := Eq.trans q41 (Cash.Proof.normMul _ _ _ _ _ q10 q35 q42)
     have q44 := @Cash.Rules.div_rule (Scale.R g) q6 (Pt.d Z (X' i) ^ 2) 2
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q16) rfl
     have q46 := Eq.trans q44 (Cash.Proof.normMul _ _ _ _ _ q14 q35 q45)
     have q47 := @Cash.Proof.ajs (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 1⟩ q15) (Cash.Proof.leaf ⟨1, 0, 1⟩ q16)
     have q48 := @Cash.Proof.cLeaf (Scale.R g) q6 q16 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q49 := @Cash.Proof.cLeaf (Scale.R g) q6 q15 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q50 := Cash.Proof.both _ _ _ _ _ _ _ q48 q49 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
     have q51 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q43 q46 q47) q50
     have q52 := Cash.Proof.normSub _ _ _ _ _ q40 q51 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
     have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q24) rfl
     have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q16) rfl
     have q56 := @Cash.Proof.aj (Scale.R g) q6 q25 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
     have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q15) rfl
     have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q26) rfl
     have q59 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) q27
     have q60 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q25 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) q27)
     have q61 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q54 q55 q56) (Cash.Proof.mulL _ _ _ _ _ _ q57 q58 q59) q60
     have q64 := fun (q1 : ¬q2 ^ 2 / 2 + q4 ^ 2 / 2 ≤ Pt.d Y (X i) ^ 2 / 2 + Pt.d Z (X' i) ^ 2 / 2) => have q53 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q52 (@Cash.Proof.negLE _ _ _ _ q1) :);
       have q62 := (Cash.Proof.hmul _ _ _ _ _ q53 (@Cash.Proof.hpos (Scale.R g) q6 (⟨2, 0, 0⟩) rfl) q61 :); have q63 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q33 q62 (@Cash.Proof.both _ _ _ _ _ _ _ _ _
       (@Cash.Proof.both _ _ _ _ q25 _ _ _ _ (@Cash.Proof.cLeaf _ _ q24 _ _ rfl) (@Cash.Proof.cLeaf _ _ q16 _ _ rfl) (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)) (@Cash.Proof.both _ _ _ _ _ q27 _ _ _ (@Cash.Proof.cLeaf _ _ q15 _ _ rfl)
       (@Cash.Proof.cLeaf _ _ q26 _ _ rfl) (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q63 :)
     exact Classical.byContradiction q64)
  rw [← inf_eq_left, eq_comm, ← Pt.d_eq_zero]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Pt.d Y (Y ⊓ Z)
   have q3 := @Scale.instIsStrictOrderedRingR g
   let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
   have q5 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (fid w X Y)) (@Cash.Proof.normAtom (Scale.R g) q4 (fid w X' Z)) (@Cash.Proof.aj _ _ _ _)
   have q6 := @Cash.Proof.normAtom (Scale.R g) q4 (fid w X (Y ⊓ Z))
   have q7 := @Cash.Proof.normAtom (Scale.R g) q4 (fid w X' (Y ⊔ Z))
   have q8 := Cash.Proof.normAdd _ _ _ _ _ q6 q7 (@Cash.Proof.ajs _ _ _ _)
   let q9 := Cash.Proof.pre (fid w X' (Y ⊔ Z)) 1 Cash.Proof.eps
   have q10 := @Cash.Proof.cLeaf (Scale.R g) q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q11 := Cash.Proof.pre (fid w X (Y ⊓ Z)) 1 Cash.Proof.eps
   have q12 := @Cash.Proof.cLeaf (Scale.R g) q4 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q13 := Cash.Proof.both _ _ _ _ _ _ _ q10 q12 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   let q14 := Cash.Proof.pre (fid w X' Z) 1 Cash.Proof.eps
   let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   have q16 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q14) q15
   let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
   let q18 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q14) q15
   have q19 := Cash.Proof.right1 _ _ _ _ _ q16 (@Cash.Proof.aj (Scale.R g) q4 q17 q18)
   let q20 := Cash.Proof.pre (fid w X Y) 1 Cash.Proof.eps
   let q21 := Cash.Proof.node q17 q18
   have q22 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) q21
   have q23 := @Cash.Proof.normSub _ q4 _ _ _ _ _ q5 (Cash.Proof.normNeg _ _ _ q8 q13) (Cash.Proof.left1 _ _ _ _ _ q19 q22)
   have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 v
   let q26 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q27 := @Cash.Proof.cLeaf (Scale.R g) q4 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 q2) q27
   let q29 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
   have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q4) q28 (@Cash.Proof.azl (Scale.R g) q4 q29)
   have q31 := fun (q25 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 0) => Cash.Proof.certify _ _ _ _ q30 q25
   have q34 := fun (q32 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q2 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 q2) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero
     (Scale.R g) q4) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) q32
   have q36 := @Cash.Proof.cLeaf (Scale.R g) q4 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q37 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q2 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 q2) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q4) (@Cash.Proof.azl
     (Scale.R g) q4 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) (@Pt.d_nonneg g A V Y (Y ⊓ Z))
   have q39 := fun (q35 : Cash.Proof.Holds Cash.Proof.Kind.gt q29) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q35 q37 q36)
   have q41 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
   let q43 := Cash.Proof.pre q2 2 Cash.Proof.eps
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q4 q43) rfl
   let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps)
   have q47 := @Cash.Proof.ajs (Scale.R g) q4 q46 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre e 1 Cash.Proof.eps))
   have q48 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 c) (@Cash.Proof.normAtom (Scale.R g) q4 e) q47
   let q49 := Cash.Proof.pre t 1 Cash.Proof.eps
   have q50 := @Cash.Proof.cLeaf (Scale.R g) q4 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q51 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre s 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q52 := Cash.Proof.both _ _ _ _ _ _ _ q50 q51 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q53 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ s t _ _ _ (@Cash.Proof.normAtom _ _ s) (@Cash.Proof.normAtom _ _ t) (@Cash.Proof.ajs _ _ _ _)) q52
   let q54 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps)
   have q55 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre e 1 Cash.Proof.eps)) q46) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q49) q54)
   have q56 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q48 q53 q55) u
   have q57 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 t) q7 (@Cash.Proof.aj _ _ _ _)
   have q58 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 e) (@Cash.Proof.normAtom (Scale.R g) q4 (fid w X' Z)) (@Cash.Proof.aj _ _ _ _)
   have q59 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre e 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := @Cash.Proof.cLeaf (Scale.R g) q4 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q61 := Cash.Proof.both _ _ _ _ _ _ _ q59 q60 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
   let q63 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q49) q62
   let q64 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   have q65 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre e 1 Cash.Proof.eps)) (Cash.Proof.node q63 q64)
   have q66 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q4 q63 q64) q65
   have q67 := Cash.Proof.normSub _ _ _ _ _ q57 (Cash.Proof.normNeg _ _ _ q58 q61) q66
   have q68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q67 (le k l)
   have q69 := Cash.Proof.left0 _ _ _ _ _ q59 (@Cash.Proof.azl (Scale.R g) q4 q46)
   have q70 := @Cash.Proof.cLeaf (Scale.R g) q4 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q71 := @Cash.Proof.right0 (Scale.R g) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q49) q62 (Cash.Proof.leaf ⟨0, 1, 0⟩ q49) Cash.Proof.z q62 q70 (@Cash.Proof.azl (Scale.R g) q4 q62)
   let q72 := Cash.Proof.node q64 q54
   have q73 := Cash.Proof.both _ _ _ _ _ _ _ q71 (@Cash.Proof.ajs (Scale.R g) q4 q54 q64) (@Cash.Proof.aj (Scale.R g) q4 q62 q72)
   have q74 := @Cash.Proof.aj (Scale.R g) q4 q46 (Cash.Proof.node q62 q72)
   have q75 := Cash.Proof.hadd _ _ _ _ _ q56 q68 (Cash.Proof.both _ _ _ _ _ _ _ q69 q73 q74)
   have q76 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q77 := Eq.trans (@Cash.Rules.div_rule (Scale.R g) q4 (q2 ^ 2) 2) (@Cash.Proof.normMul _ _ _ _ _ _ _ (@Cash.Proof.powDouble _ _ q2 1 _ _ (@Cash.Proof.normPowOne _ _ q2 _ (@Cash.Proof.normAtom (Scale.R g) q4 q2)) q42)
     (@Cash.Proof.invConst _ _ _ _ _ (@Cash.Proof.normNat _ _ 2) (@Cash.Proof.mLeaf _ _ _ _ _ _ _ _ (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps) rfl)) q44)
   have q78 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd _ _ c _ q46 _ _ (@Cash.Proof.normAtom (Scale.R g) q4 c) (@Cash.Proof.normAtom (Scale.R g) q4 (fid w X Y)) (@Cash.Proof.ajs _ _ q46 _)) q77 (@Cash.Proof.left1 _ _ _ q46 _ _ _
     (@Cash.Proof.aj _ _ q46 _) (@Cash.Proof.aj _ _ _ _))
   have q79 := @Cash.Proof.cLeaf (Scale.R g) q4 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q80 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre c 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q81 := @Cash.Proof.cLeaf (Scale.R g) q4 q43 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q82 := Cash.Proof.both _ _ _ _ _ _ _ q80 q81 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q83 := Cash.Proof.both _ _ _ _ _ _ _ q79 q82 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q84 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ s _ _ _ _ (@Cash.Proof.normAtom _ _ s) q6 (@Cash.Proof.aj _ _ _ _)) (Cash.Proof.normNeg _ _ _ q78 q83) (@Cash.Proof.ajs _ _ _ _)
   have q85 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q84 (gap h r)
   have q86 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre s 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
   have q88 := Cash.Proof.right0 _ _ _ _ _ q86 (@Cash.Proof.azl (Scale.R g) q4 q87)
   have q89 := Cash.Proof.left1 _ _ _ _ _ q88 (@Cash.Proof.aj (Scale.R g) q4 q64 q87)
   let q90 := Cash.Proof.node q64 q87
   have q91 := Cash.Proof.left1 _ _ _ _ _ q89 (@Cash.Proof.aj (Scale.R g) q4 q62 q90)
   let q92 := Cash.Proof.leaf ⟨0, 1, 1⟩ q43
   have q93 := Cash.Proof.right0 _ _ _ _ _ q80 (@Cash.Proof.azl (Scale.R g) q4 q92)
   let q94 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
   have q95 := Cash.Proof.right1 _ _ _ _ _ q93 (@Cash.Proof.aj (Scale.R g) q4 q94 q92)
   let q96 := Cash.Proof.node q62 q90
   have q97 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node q94 q92) q96
   have q98 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q75 q85 (Cash.Proof.both _ _ _ _ _ _ _ q95 q91 q97)
   have q100 := @Cash.Proof.cLeaf (Scale.R g) q4 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q101 := @Cash.Proof.cLeaf (Scale.R g) q4 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q102 := Cash.Proof.both _ _ _ _ _ _ _ q60 q101 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q103 := Cash.Proof.both _ _ _ _ _ _ _ q100 q102 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q104 := @Cash.Proof.both (Scale.R g) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) q21 q94 q96 Cash.Proof.z Cash.Proof.z Cash.Proof.z q79 q103 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q106 := fun (q1 : ¬q2 = 0) => have q40 := (Or.resolve_left (Or.imp q31 q34 (Cash.Proof.neCases _ _ _ q1)) q39 :); have q45 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q40 q40 q42) (@Cash.Proof.hpos
     (Scale.R g) q4 (⟨1, 0, 1⟩) rfl) q44 :); have q99 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q45 q98 (@Cash.Proof.right0 _ _ _ q96 _ q94 _ (@Cash.Proof.right1 _ _ q94 q92 _ _ q94 q81 (@Cash.Proof.azr _ _ q94))
     (@Cash.Proof.aj _ _ q94 q96)) :); have q105 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q99 q104 :); (Cash.Proof.hfalse q105 :)
   exact Classical.byContradiction q106)

theorem shift (a : g.R) : L.Best w (fun i => (X i).shift a) (Y.shift a) c := by
  refine ⟨L.shift h.rate a,fun {Z e} r => ?_⟩
  rw [show Z = (Z.shift (-a)).shift a by simp]
  simpa only [fid,Pt.d_shift_shift] using h.le (L.shift r (-a))

end Best

theorem best_zero (L : Tariff V) (w : Weights) :
    L.Best w (fun _ => 0) 0 0 :=
  ⟨L.zero, fun r => by rw [fid_diag,Pt.d_self]; (set_option backward.isDefEq.respectTransparency false in
                                                 rename_i qi1 qi2
                                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                 have q3 := @Scale.instIsStrictOrderedRingR g
                                                 let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
                                                 have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q4) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                 have q6 := @Cash.Proof.azr (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps))
                                                 have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 qi2) q5 q6
                                                 have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (nonneg _ r)
                                                 have q9 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normZero (Scale.R g) q4)
                                                 have q10 := Cash.Proof.powDouble _ _ _ _ q9 (@Cash.Proof.mzl (Scale.R g) q4 Cash.Proof.z)
                                                 have q11 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps) rfl
                                                 have q12 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (Scale.R g) q4 2) q11
                                                 have q13 := @Cash.Proof.mzl (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps)
                                                 have q14 := Eq.trans (@Cash.Rules.div_rule (Scale.R g) q4 (0 ^ 2) 2) (Cash.Proof.normMul _ _ _ _ _ q10 q12 q13)
                                                 have q15 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q4) q14 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                 have q16 := @Cash.Proof.normAtom (Scale.R g) q4 (fid w (fun x => 0) qi1)
                                                 have q17 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 qi2) q16 (@Cash.Proof.ajs _ _ _ _)
                                                 have q18 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q19 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre (fid w (fun x => 0) qi1) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q20 := Cash.Proof.both _ _ _ _ _ _ _ q19 q18 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                 have q21 := @Cash.Proof.azl (Scale.R g) q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (fid w (fun x => 0) qi1) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                   (Cash.Proof.pre qi2 1 Cash.Proof.eps)))
                                                 have q22 := Cash.Proof.normSub _ _ _ _ _ q15 (Cash.Proof.normNeg _ _ _ q17 q20) q21
                                                 have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ q16 q5 (@Cash.Proof.azr _ _ _)) (@fid_nonneg g A V w (fun x => 0) qi1)
                                                 have q25 := @Cash.Proof.azl (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps))
                                                 have q26 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre (fid w (fun x => 0) qi1) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q29 := fun (q1 : ¬0 + 0 ^ 2 / 2 ≤ qi2 + fid w (fun x => 0) qi1) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q22 (@Cash.Proof.negLE _ _ _ _ q1) :);
                                                   have q27 := (Cash.Proof.hadd _ _ _ _ _ q23 q24 (Cash.Proof.left0 _ _ _ _ _ q26 q25) :); have q28 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q27 q18 :); (Cash.Proof.hfalse q28 :)
                                                 exact Classical.byContradiction q29)⟩

end Tariff

/-- A three-input update with the standard stability properties. -/
structure Stable (w : Weights) (P : (Pin → V.Pt) → V.Pt) : Prop where
  zero : P (fun _ => 0) = 0
  tr (X) : (P X).tr = w.E (fun i => (X i).tr)
  mono {X Y : Pin → V.Pt} : (∀ i, X i ≤ Y i) → P X ≤ P Y
  d (X Y) : (P X).d (P Y) ≤ w.E (fun i => (X i).d (Y i))

namespace Stable
variable {w : Weights} {P : (Pin → V.Pt) → V.Pt}

theorem of_best {L : Tariff V} {c : (Pin → V.Pt) → g.R}
    (b : ∀ X, L.Best w X (P X) (c X)) : Stable w P :=
  ⟨((b _).unique (L.best_zero w)).1,fun _ => (b _).tr,
    (b _).mono (b _),fun _ _ => (b _).d (b _)⟩

variable (h : Stable w P) (X Y : Pin → V.Pt)
include h

private theorem shift_nn {a : Pin → g.R} (p : ∀ i, 0 ≤ a i) :
    P (fun i => (X i).shift (a i)) = (P X).shift (w.E a) := by
  let Y i := (X i).shift (a i)
  let m := V.mass.sqrt
  have mn : 0 ≤ m := V.mass.sqrt_props.1
  have mm : m^2 = V.mass :=
    V.mass.sqrt_props.2.trans (max_eq_left V.mass_nonneg)
  have b : (P X).d (P Y) ≤ w.E a * m := (h.d X Y).trans (by
    (suffices q0 : ∀ (i : Pin), Pt.d (X i) (Y i) ≤ a i * m from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Sums.self (Scale.R g) Scale.instFieldR Pin (Weights.E w) (Weights.instSummatorRPinE w) (fun i => Pt.d (X i) (Y i)) True.intro
        have q2 := @Sums.self (Scale.R g) Scale.instFieldR Pin (Weights.E w) (Weights.instSummatorRPinE w) (fun i => a i) True.intro
        exact @Sums.pointwise _ _ _ _ _ _ false (Weights.instAscendRPinELeFalse w) _ _ _ _ q1 (Sums.mul_right _ m q2) True.intro q0)); intro i
    apply (sq_le_sq₀ (Pt.d_nonneg ..) (mul_nonneg (p _) mn)).mp
    rw [mul_pow,mm]
    unfold Y
    (suffices q0 : ∀ (x15 : Scale.R g), (Scale.R g) → @LE.le (Scale.R g) _ ((x15 - (x15 + a i)) ^ 2) (@HMul.hMul (Scale.R g) (Scale.R g) (Scale.R g) _ (@HPow.hPow (Scale.R g) ℕ (Scale.R g) (@instHPow (Scale.R g) ℕ (@NPow.toPow
       (Scale.R g) Scale.instFieldR.toCommMonoid.toNPow)) (a i) 2) 1) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) Pt.pair (X i) (X i) (Pt.joint (X i) (X i))
        have q2 := @Joint.stat_mass g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) Pt.pair (X i) (X i) (Pt.joint (X i) (X i))
        have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
        have q6 := @Joint.last _ A V (X i) (X i) (Pt.joint (X i) (X i)) _ q5
        exact Joint.stat_le _ (Joint.stat_d _ q1 (Joint.rep_shift _ (a i) q1)) (Joint.stat_mul _ (a i ^ 2 :) q2) q6); intro _ _)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     have q2 := @Scale.instIsStrictOrderedRingR g
     let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
     have q4 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q5 := @Cash.Proof.azl (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (a i) 1 Cash.Proof.eps))
     have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi1) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi1) (@Cash.Proof.normAtom _ _ _)
       (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _))) (Cash.Proof.right0 _ _ _ _ _ q4 q5)
     have q7 := Cash.Proof.preB (a i) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q3 Cash.Proof.eps)
     have q8 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q7 rfl
     have q9 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q6) q8
     have q10 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (a i))
     have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
     have q12 := @Cash.Proof.epsR (Scale.R g) q3 (Cash.Proof.pre (a i) 2 Cash.Proof.eps)
     have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
     have q14 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q10 q11) (@Cash.Proof.normOne (Scale.R g) q3) q13
     have q15 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (a i) 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q16 := Cash.Proof.normSub _ _ _ _ _ q9 (Cash.Proof.normNeg _ _ _ q14 q15) q15
     have q19 := fun (q1 : ¬(qi1 - (qi1 + a i)) ^ 2 ≤ a i ^ 2 * 1) => have q17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (Cash.Proof.negLE _ _ _ q1) :); have q18 := (Cash.Proof.hadd _ _ _ _ _ q17 (@Cash.Proof.hz (Scale.R g) q3)
       (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z) :); (Cash.Proof.hfalse q18 :)
     exact Classical.byContradiction q19))
  have t : (P Y).tr = (P X).tr + w.E a * V.mass := by
    rw [h.tr,h.tr]
    (suffices q0 : ∀ (i : Pin), Pt.tr (Y i) = Pt.tr (X i) + a i * Obj.mass V from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Sums.self (Scale.R g) Scale.instFieldR Pin (Weights.E w) (Weights.instSummatorRPinE w) (fun i => Pt.tr (Y i)) True.intro
        have q2 := @Sums.self (Scale.R g) Scale.instFieldR Pin (Weights.E w) (Weights.instSummatorRPinE w) (fun i => Pt.tr (X i)) True.intro
        have q3 := @Sums.self (Scale.R g) Scale.instFieldR Pin (Weights.E w) (Weights.instSummatorRPinE w) (fun i => a i) True.intro
        exact @Sums.pointwise _ _ _ _ _ _ false (ascendEq (Weights.E w)) _ _ _ _ q1 (Sums.add _ q2 (Sums.mul_right _ (Obj.mass V) q3)) True.intro q0)); intro i; exact Pt.tr_shift ..
  have b₂ := pow_le_pow_left₀ (Pt.d_nonneg ..) b 2
  rw [mul_pow,mm] at b₂
  change P Y = _
  rw [eq_comm, ← Pt.d_eq_zero]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Weights.E w a
   let q3 := Pt.d (Pt.shift (P X) q2) (P Y)
   have q4 := @Scale.instIsStrictOrderedRingR g
   let q5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
   have q6 := @Cash.Proof.normAtom (Scale.R g) q5 (Pt.tr (P X))
   have q7 := @Cash.Proof.epsL (Scale.R g) q5 (Cash.Proof.pre (Obj.mass V) 1 Cash.Proof.eps)
   have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q7) rfl
   have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q2) (@Cash.Proof.normAtom (Scale.R g) q5 (Obj.mass V)) q8
   have q10 := Cash.Proof.normAdd _ _ _ _ _ q6 q9 (@Cash.Proof.ajs _ _ _ _)
   have q11 := @Cash.Proof.normAtom (Scale.R g) q5 (Pt.tr (P Y))
   let q12 := Cash.Proof.pre (Pt.tr (P Y)) 1 Cash.Proof.eps
   have q13 := @Cash.Proof.cLeaf (Scale.R g) q5 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q14 := Cash.Proof.normSub _ _ _ _ _ q10 (Cash.Proof.normNeg _ _ _ q11 q13) (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q15 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q14 t
   let q16 := Cash.Proof.pre (Pt.tr (P X)) 1 Cash.Proof.eps
   have q17 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q5 q16)
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
   have q19 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q5 q12)
   have q20 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q19 rfl
   let q21 := Cash.Proof.pre q2 1 q16
   let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
   let q23 := Cash.Proof.pre q2 1 q12
   let q24 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
   have q25 := Cash.Proof.mulL _ _ _ _ _ _ q18 q20 (@Cash.Proof.aj (Scale.R g) q5 q22 q24)
   have q26 := @Cash.Proof.epsR (Scale.R g) q5 (Cash.Proof.pre (Obj.mass V) 1 Cash.Proof.eps)
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q2 _ _ _ 1 1 q26) rfl
   let q28 := Cash.Proof.pre q2 2 (Cash.Proof.pre (Obj.mass V) 1 Cash.Proof.eps)
   let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
   let q30 := Cash.Proof.node q22 q24
   have q31 := Cash.Proof.mulL _ _ _ _ _ _ q27 q25 (@Cash.Proof.aj (Scale.R g) q5 q29 q30)
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q5 q28) (@Eq.refl Bool true)
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q5 q21) (@Eq.refl Bool true)
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q5 q23) (@Eq.refl Bool true)
   let q35 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
   let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
   have q37 := Cash.Proof.mulL _ _ _ _ _ _ q33 q34 (@Cash.Proof.aj (Scale.R g) q5 q35 q36)
   have q38 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q28) (Cash.Proof.node q35 q36)
   have q39 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q15 q31) (Cash.Proof.mulL _ _ _ _ _ _ q32 q37 q38)
   have q40 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q5 Cash.Proof.eps)
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
   have q42 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ q2 _ (@Cash.Proof.normAtom (Scale.R g) q5 q2)) q41
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 2 q7) rfl
   have q44 := @Cash.Proof.normMul (Scale.R g) _ (q2 ^ 2) (Obj.mass V) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Obj.mass V) 1 Cash.Proof.eps)) q29 q42 (@Cash.Proof.normAtom
     (Scale.R g) q5 (Obj.mass V)) q43
   let q45 := Cash.Proof.pre (Pt.d (P X) (P Y)) 2 Cash.Proof.eps
   have q46 := @Cash.Proof.cLeaf (Scale.R g) q5 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q47 := Cash.Proof.preB (Pt.d (P X) (P Y)) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q5 Cash.Proof.eps)
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
   have q49 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) q48
   have q50 := Cash.Proof.normSub _ _ _ _ _ q44 (Cash.Proof.normNeg _ _ _ q49 q46) (@Cash.Proof.ajs _ _ q29 _)
   have q51 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q50 b₂
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q5 q45) rfl
   have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q5 q28) rfl
   let q54 := Cash.Proof.leaf ⟨1, 0, 1⟩ q28
   have q55 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.leaf ⟨0, 1, 1⟩ q45) q54
   have q56 := Cash.Proof.hmul _ _ _ _ _ q51 (@Cash.Proof.hpos (Scale.R g) q5 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q52 q53 q55)
   let q58 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q59 := @Cash.Proof.cLeaf (Scale.R g) q5 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q3) q59
   let q61 := Cash.Proof.leaf ⟨0, 1, 0⟩ q58
   have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q5) q60 (@Cash.Proof.azl (Scale.R g) q5 q61)
   have q63 := fun (q57 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 0) => Cash.Proof.certify _ _ _ _ q62 q57
   have q66 := fun (q64 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 q3) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q3 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q3) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero
     (Scale.R g) q5) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) q64
   have q68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q3 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q3) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q5) (@Cash.Proof.azl _ _ _))
     (@Cash.Proof.azr _ _ _)) (@Pt.d_nonneg g A V (Pt.shift (P X) q2) (P Y))
   have q69 := @Cash.Proof.cLeaf (Scale.R g) q5 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q71 := fun (q67 : Cash.Proof.Holds Cash.Proof.Kind.gt q61) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q67 q68 q69)
   have q73 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q5 Cash.Proof.eps)
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
   let q75 := Cash.Proof.pre q3 2 Cash.Proof.eps
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q5 q75) (@Eq.refl Bool true)
   have q79 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q5 q16)
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q79 rfl
   have q81 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q5 q12)
   have q82 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q81 rfl
   let q83 := Cash.Proof.leaf ⟨2, 0, 0⟩ q21
   let q84 := Cash.Proof.leaf ⟨0, 2, 0⟩ q23
   have q85 := Cash.Proof.mulR _ _ _ _ _ _ q80 q82 (@Cash.Proof.aj (Scale.R g) q5 q83 q84)
   have q86 := @Cash.Proof.epsL (Scale.R g) q5 (Cash.Proof.pre q2 1 Cash.Proof.eps)
   have q87 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q86 rfl
   have q88 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q5 2) (@Cash.Proof.normAtom (Scale.R g) q5 q2) q87
   have q89 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
   have q90 := Cash.Proof.normSub _ _ _ _ _ q6 (Cash.Proof.normNeg _ _ _ q11 q13) q89
   have q91 := Cash.Proof.normAdd _ _ _ _ _ q49 (Cash.Proof.normMul _ _ _ _ _ q88 q90 q85) (@Cash.Proof.aj _ _ _ _)
   have q92 := Cash.Proof.normAdd _ _ _ _ _ q91 (@Cash.Proof.normMul _ _ _ _ _ _ q29 q42 (@Cash.Proof.normAtom (Scale.R g) q5 (Obj.mass V)) q43) (@Cash.Proof.left0 _ _ _ _ q29 _ _ (@Cash.Proof.aj _ _ _ q29) (@Cash.Proof.aj _ _ _ _))
   have q93 := @Cash.Proof.cLeaf (Scale.R g) q5 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q94 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ q3 _ (@Cash.Proof.normAtom (Scale.R g) q5 q3)) q74
   let q95 := Cash.Proof.leaf ⟨0, 1, 0⟩ q75
   let q96 := Cash.Proof.node q29 q95
   have q97 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q45) q96
   have q98 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q5 q29 q95) q97
   have q99 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q45) q96) (Cash.Proof.node q83 q84)
   have q100 := Cash.Proof.normSub _ _ _ _ _ q92 (Cash.Proof.normNeg _ _ _ q94 q93) (Cash.Proof.left0 _ _ _ _ _ q98 q99)
   have q101 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q100 (@Pt.d_shift_sq g A V (P X) (P Y) q2)
   have q102 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q5 q21) rfl
   have q103 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q5 q23) rfl
   have q104 := @Cash.Proof.mulL (Scale.R g) _ q83 q84 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q22 q24 q30 q102 q103 (@Cash.Proof.aj (Scale.R g) q5 q22 q24)
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q5 q45) rfl
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q5 q75) rfl
   let q107 := Cash.Proof.leaf ⟨0, 1, 1⟩ q75
   have q108 := Cash.Proof.mulL _ _ _ _ _ _ q53 q106 (@Cash.Proof.aj (Scale.R g) q5 q54 q107)
   let q109 := Cash.Proof.node q54 q107
   have q110 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ q45) q109
   have q111 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q45) q109) q30
   have q112 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q105 q108 q110) q104 q111
   have q113 := @Cash.Proof.cLeaf (Scale.R g) q5 q45 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q114 := @Cash.Proof.aLeaf (Scale.R g) q5 q28 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
   have q115 := @Cash.Proof.cLeaf (Scale.R g) q5 q75 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q116 := @Cash.Proof.both (Scale.R g) _ q54 (Cash.Proof.leaf ⟨1, 0, 1⟩ q75) q54 q107 q29 Cash.Proof.z q29 q114 q115 (@Cash.Proof.azr (Scale.R g) q5 q29)
   have q117 := Cash.Proof.both _ _ _ _ _ _ _ q113 q116 (@Cash.Proof.azl (Scale.R g) q5 q29)
   have q118 := Cash.Proof.right0 _ _ _ _ _ q117 (@Cash.Proof.aj (Scale.R g) q5 q29 q30)
   have q121 := fun (q1 : ¬q3 = 0) => have q72 := (Or.resolve_left (Or.imp q63 q66 (Cash.Proof.neCases _ _ _ q1)) q71 :); have q77 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q72 q72 q74) (@Cash.Proof.hpos
     (Scale.R g) q5 (⟨1, 0, 1⟩) rfl) q76 :); have q78 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q56 q77 (@Cash.Proof.left1 _ _ _ q54 _ _ _ (@Cash.Proof.aj _ _ q54 _) (@Cash.Proof.aj _ _ _ _)) :);
     have q119 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q78 (Cash.Proof.heqMul _ _ _ q101 q112) q118 :); have q120 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q39 q119 (@Cash.Proof.both _ _ _ _ q29 q30 _ _ _
     (@Cash.Proof.cLeaf _ _ q28 _ _ (@Eq.refl Bool true)) (@Cash.Proof.both _ _ q35 q36 q22 q24 _ _ _ (@Cash.Proof.cLeaf _ _ q21 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ q23 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ _))
     (@Cash.Proof.azl _ _ _)) :); (Cash.Proof.hfalse q120 :)
   exact Classical.byContradiction q121)

theorem shift_var (a : Pin → g.R) :
    P (fun i => (X i).shift (a i)) = (P X).shift (w.E a) := by
  let b i := |a i|
  have l := h.shift_nn (fun i => (X i).shift (a i))
    (show ∀ i, 0 ≤ b i from fun _ => abs_nonneg _)
  simp only [Pt.shift_shift] at l
  rw [h.shift_nn X (show ∀ i, 0 ≤ a i + b i from fun _ => by (set_option backward.isDefEq.respectTransparency false in
                                                              rename_i qi1
                                                              have q2 := @Scale.instIsStrictOrderedRingR g
                                                              let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                                                              have q4 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (a qi1) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (a qi1)) q4
                                                              have q6 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (a qi1) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q7 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |a qi1| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                                                (a qi1) 1 Cash.Proof.eps))
                                                              have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (|a qi1|)) (Cash.Proof.normNeg _ _ _ q5 q6) q7
                                                              have q9 := And.right (@Cash.Rules.abs_rule (Scale.R g) q3 (a qi1))
                                                              have q10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (And.left (And.right q9))
                                                              have q11 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre |a qi1| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q12 := Cash.Proof.both _ _ _ _ _ _ _ q11 q4 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                                              have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (a qi1)) (@Cash.Proof.normAtom (Scale.R g) q3 (|a qi1|))
                                                                (@Cash.Proof.ajs _ _ _ _)) q12
                                                              have q14 := @Cash.Proof.azl (Scale.R g) q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |a qi1| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                                                (a qi1) 1 Cash.Proof.eps)))
                                                              have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) q13 q14
                                                              have q18 := fun (q1 : ¬0 ≤ a qi1 + b qi1) => have q16 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q15 (Cash.Proof.negLE _ _ _ q1) :);
                                                                (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q10 q16 q12) :)
                                                              exact Classical.byContradiction q18)),
    show w.E (fun i => a i + b i) = w.E a + w.E b by (suffices q0 : ((Weights.E w fun i => a i) + Weights.E w fun i => b i) = (Weights.E w fun i => a i) + Weights.E w fun i => b i from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         have q1 := @Sums.self (Scale.R g) Scale.instFieldR Pin (Weights.E w) (Weights.instSummatorRPinE w) (fun i => a i) True.intro
                                                         have q2 := @Sums.self (Scale.R g) Scale.instFieldR Pin (Weights.E w) (Weights.instSummatorRPinE w) (fun i => b i) True.intro
                                                         have q3 := @Eq.refl (Scale.R g) (Weights.E w a + Weights.E w b)
                                                         have q4 := @congrArg₂ _ _ Prop Eq _ _ _ _ (Sums.eq (Sums.add _ q1 q2)) q3
                                                         exact Eq.mpr (id q4) q0)); rfl] at l
  simpa using congrArg (fun z => z.shift (-(w.E b))) l.symm

theorem shift (a : g.R) : P (fun i => (X i).shift a) = (P X).shift a := by
  rw [h.shift_var,Weights.E_const]

theorem const_var (a : Pin → g.R) : P (fun i => V.const (a i)) = V.const (w.E a) := by
  simpa [h.zero] using h.shift_var (fun _ => 0) a

theorem const (a : g.R) : P (fun _ => V.const a) = V.const a := by
  rw [h.const_var,Weights.E_const]

theorem box_var {a : Pin → g.R} (b : ∀ i, (X i).box (a i)) : (P X).box (w.E a) := by
  unfold Pt.box
  rw [show -w.E a = w.E (fun i => -a i) by (suffices q0 : (-Weights.E w fun i => a i) = -Weights.E w fun i => a i from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               have q1 := @Sums.self (Scale.R g) Scale.instFieldR Pin (Weights.E w) (Weights.instSummatorRPinE w) (fun i => a i) True.intro
                                               have q2 := @congrArg₂ _ _ Prop Eq _ _ _ _ (@Eq.refl (Scale.R g) (-Weights.E w a)) (Sums.eq (Sums.neg _ q1))
                                               exact Eq.mpr (id q2) q0)); rfl, ← h.const_var, ← h.const_var]
  exact ⟨h.mono fun _ => (b _).1,h.mono fun _ => (b _).2⟩

theorem box {a : g.R} (b : ∀ i, (X i).box a) : (P X).box a := by
  simpa [Weights.E_const] using h.box_var X b

theorem owe_var (a : Pin → g.R) :
    (P X).owe (P Y) (w.E a) ≤ w.E (fun i => (X i).owe (Y i) (a i)) := by
  refine (Pt.owe_bound _ _ (P (fun i => (X i).shift (a i) ⊔ Y i)) (by
    rw [← h.shift_var]; exact h.mono fun _ => le_sup_left)
    (h.mono fun _ => le_sup_right)).trans ?_
  rw [h.tr,h.tr]
  (suffices q0 : ∀ (i : Pin), Pt.tr (Pt.shift (X i) (a i) ⊔ Y i) - Pt.tr (Y i) ≤ Pt.owe (X i) (Y i) (a i) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Sums.self (Scale.R g) Scale.instFieldR Pin (Weights.E w) (Weights.instSummatorRPinE w) (fun i => Pt.owe (X i) (Y i) (a i)) True.intro
      exact @Sums.pointwise _ _ _ _ _ _ false (Weights.instAscendRPinELeFalse w) _ _ _ _ (@Sums.sub _ _ _ _ _ _ _ _ _ (@Sums.self _ _ _ _ _ _ True.intro) (@Sums.self _ _ _ _ _ _ True.intro)) q1 True.intro q0)); intro; exact le_rfl

theorem owe (a : g.R) :
    (P X).owe (P Y) a ≤ w.E (fun i => (X i).owe (Y i) a) := by
  simpa [Weights.E_const] using h.owe_var X Y (fun _ => a)

theorem tail_var (a : Pin → g.R) :
    (P X).tail (P Y) (w.E a) ≤ w.E (fun i => (X i).tail (Y i) (a i)) := by
  exact (Pt.tail_bound _ _ (P (fun i => (X i).shift (a i) ⊔ Y i)) (by
    rw [← h.shift_var]; exact h.mono fun _ => le_sup_left)
    (h.mono fun _ => le_sup_right)).trans (h.d ..)

theorem tail (a : g.R) :
    (P X).tail (P Y) a ≤ w.E (fun i => (X i).tail (Y i) a) := by
  simpa [Weights.E_const] using h.tail_var X Y (fun _ => a)

theorem d₁ : (P X).d₁ (P Y) ≤ w.E (fun i => (X i).d₁ (Y i)) := by
  unfold Pt.d₁; (suffices q0 : Pt.owe (P X) (P Y) 0 + Pt.owe (P Y) (P X) 0 ≤ (Weights.E w fun i => Pt.owe (X i) (Y i) 0) + Weights.E w fun i => Pt.owe (Y i) (X i) 0 from (by
                    set_option backward.isDefEq.respectTransparency false in
                    have q1 := @Eq.refl (Scale.R g) (Pt.owe (P X) (P Y) 0 + Pt.owe (P Y) (P X) 0)
                    have q2 := @Sums.self (Scale.R g) Scale.instFieldR Pin (Weights.E w) (Weights.instSummatorRPinE w) (fun i => Pt.owe (X i) (Y i) 0) True.intro
                    have q3 := @Sums.self (Scale.R g) Scale.instFieldR Pin (Weights.E w) (Weights.instSummatorRPinE w) (fun i => Pt.owe (Y i) (X i) 0) True.intro
                    have q4 := @congrArg₂ _ _ Prop LE.le _ _ _ _ q1 (Sums.eq (Sums.add _ q2 q3))
                    exact Eq.mpr (id q4) q0))
  exact add_le_add (h.owe ..) (h.owe ..)

theorem norm : (P X).norm ≤ w.E (fun i => (X i).norm) := by
  simpa [h.zero] using h.d X (fun _ => 0)

end Stable
end OAI.NumberTheory.RankCircuits.Arena
