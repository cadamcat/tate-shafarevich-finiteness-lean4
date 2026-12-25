-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.Modify.Sound
import OAI.NumberTheory.RankCircuits.Tally.NSA

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096
open scoped HX.Sizes

namespace Curve
open Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} [H.Rolls] {t : Roof G} {W : Curve C H t.double}
  {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj} {p : HPrime}

open scoped Tally

variable [W.Graded] [W.IsFree]

namespace Cover

variable (a : Cover W X X') (b : Cover W Y Y')

theorem grade_gain {f f' g}
    (h : a.root.Arrow b.root f g) (pass : a.Passes b g f')
    (U : X.Sub) (V : Y.Sub) :
    a.gain U + b.gain V + a.label.rebate b.label f U V ≤
    a.gain (f.stop U V) + b.gain (f.pass U V) + a.root.rebate b.root f U V := by
  have : Legal X' := a.legal_out
  have : Legal Y' := b.legal_out
  unfold gain rebate
  (suffices q0 : ∀ i ∈ t.pays, gainAt a U i + gainAt b V i + refund (label a) (label b) f U V i ≤ gainAt a (Hom.stop f U V) i + gainAt b (Hom.pass f U V) i + refund a.root b.root f U V i from (by
      rename_i qi1 _ _ qi2
      set_option backward.isDefEq.respectTransparency false in
      let q4 : (Space.{1}) := internalSpace Dyn
      have q10 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El hPrimes) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (@Obj.instAllLegal G κC C) X q1 :); have q6 := (Plot.app (@legal_gainAt G κC C κH H qi1 t W q1) q5 :);
        have q7 := (@legal_auto _ _ _ (@instAllLegal G κC C κH H qi1 t W X X') a q1 :); have q8 := (@legal_auto _ _ _ (@Sub.instAllLegal G κC C X) U q1 :); (Plot.app (Plot.app (Plot.app (Plot.app q6 (qi2 q1)) q7) q8) q3 :)
      let q11 := Space.witness q4
      have q12 := @legal_fun (NSA.Obj.El hPrimes) (fun x => Scale.R G) q4 q11 (instLawElInternalSpaceDyn hPrimes) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => gainAt a U i) q10
      have q13 := @Roof.pays_light G t
      let q14 : ((NSA.Obj.El hPrimes → Scale.R G) → Scale.R G) := Scale.sumOn t.pays
      let q15 := HMeasure.count t.pays
      have q16 := @Scale.Small.testable _ _ (@Scale.light_small _ _ _ (@Roof.pays_small G t))
      have q17 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q16
      have q18 := @Scale.instModMassCountOfLight _ _ _ q13
      have q19 := @Tally.Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El hPrimes) q14 (Tally.instSummatorRElReval q15) (fun i => gainAt a U i) q12
      have q28 := fun (q20 : Probe) (q21 : NSA.Obj.El q20.obj → NSA.Obj.El hPrimes) (q22 : Plot q21) => have q23 := (@legal_auto _ _ _ (@Obj.instAllLegal G κC C) Y q20 :); have q24 := (Plot.app
        (@legal_gainAt G κC C κH H qi1 t W q20) q23 :); have q25 := (@legal_auto _ _ _ (@instAllLegal G κC C κH H qi1 t W Y Y') b q20 :); have q26 := (@legal_auto _ _ _ (@Sub.instAllLegal G κC C Y) V q20 :); have q27 := (Plot.app (Plot.app
        (Plot.app q24 (this q20)) q25) q26 :); (Plot.app q27 q22 :)
      have q29 := @legal_fun (NSA.Obj.El hPrimes) (fun x => Scale.R G) q4 q11 (instLawElInternalSpaceDyn hPrimes) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => gainAt b V i) q28
      have q30 := @Tally.Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El hPrimes) q14 (Tally.instSummatorRElReval q15) (fun i => gainAt b V i) q29
      have q44 := fun (q31 : Probe) (q32 : NSA.Obj.El q31.obj → NSA.Obj.El hPrimes) (q33 : Plot q32) => have q34 := (@legal_auto _ _ _ (@Obj.instAllLegal G κC C) X q31 :); have q35 := (Plot.app (@legal_refund G κC C κH H t
        (modified W) q31) q34 :); have q36 := (@legal_auto _ _ _ (@Obj.instAllLegal G κC C) Y q31 :); have q37 := (Plot.app (Plot.app (Plot.app q35 q36) (qi2 q31)) (this q31) :); have q38 := (@legal_auto _ _ _ (@allLegal G κC C κH H t
        (modified W) X X') (label a) q31 :); have q39 := (@legal_auto _ _ _ (@allLegal G κC C κH H t (modified W) Y Y') (label b) q31 :); have q40 := (@legal_auto _ _ _ (@Hom.instAllLegal G κC C X Y) f q31 :); have q41 := (@legal_auto _ _ _
        (@Sub.instAllLegal G κC C X) U q31 :); have q42 := (Plot.app (Plot.app (Plot.app (Plot.app q37 q38) q39) q40) q41 :); have q43 := (@legal_auto _ _ _ (@Sub.instAllLegal G κC C Y) V q31 :); (Plot.app (Plot.app q42 q43) q33 :)
      have q45 := @legal_fun (NSA.Obj.El hPrimes) (fun x => Scale.R G) q4 q11 (instLawElInternalSpaceDyn hPrimes) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => refund (label a) (label b) f U V i) q44
      have q46 := @Tally.Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El hPrimes) q14 (Tally.instSummatorRElReval q15) (fun i => refund (label a) (label b) f U V i) q45
      have q55 := fun (q47 : Probe) (q48 : NSA.Obj.El q47.obj → NSA.Obj.El hPrimes) (q49 : Plot q48) => have q50 := (@legal_auto _ _ _ (@Obj.instAllLegal G κC C) X q47 :); have q51 := (Plot.app
        (@legal_gainAt G κC C κH H qi1 t W q47) q50 :); have q52 := (@legal_auto _ _ _ (@instAllLegal G κC C κH H qi1 t W X X') a q47 :); have q53 := (@legal_auto _ _ _ (@Sub.instAllLegal G κC C X) (Hom.stop f U V) q47 :);
        have q54 := (Plot.app (Plot.app (Plot.app q51 (qi2 q47)) q52) q53 :); (Plot.app q54 q49 :)
      have q56 := @legal_fun (NSA.Obj.El hPrimes) (fun x => Scale.R G) q4 q11 (instLawElInternalSpaceDyn hPrimes) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => gainAt a (Hom.stop f U V) i) q55
      have q57 := @Tally.Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El hPrimes) q14 (Tally.instSummatorRElReval q15) (fun i => gainAt a (Hom.stop f U V) i) q56
      have q66 := fun (q58 : Probe) (q59 : NSA.Obj.El q58.obj → NSA.Obj.El hPrimes) (q60 : Plot q59) => have q61 := (@legal_auto _ _ _ (@Obj.instAllLegal G κC C) Y q58 :); have q62 := (Plot.app
        (@legal_gainAt G κC C κH H qi1 t W q58) q61 :); have q63 := (@legal_auto _ _ _ (@instAllLegal G κC C κH H qi1 t W Y Y') b q58 :); have q64 := (@legal_auto _ _ _ (@Sub.instAllLegal G κC C Y) (Hom.pass f U V) q58 :);
        have q65 := (Plot.app (Plot.app (Plot.app q62 (this q58)) q63) q64 :); (Plot.app q65 q60 :)
      have q67 := @legal_fun (NSA.Obj.El hPrimes) (fun x => Scale.R G) q4 q11 (instLawElInternalSpaceDyn hPrimes) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => gainAt b (Hom.pass f U V) i) q66
      have q68 := @Tally.Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El hPrimes) q14 (Tally.instSummatorRElReval q15) (fun i => gainAt b (Hom.pass f U V) i) q67
      have q87 := fun (q69 : Probe) (q70 : NSA.Obj.El q69.obj → NSA.Obj.El hPrimes) (q71 : Plot q70) => have q72 := (@legal_auto _ _ _ (@Obj.instAllLegal G κC C) X q69 :); have q73 := (Plot.app (@legal_refund G κC C κH H
        (Roof.double t) W q69) q72 :); have q74 := (@legal_auto _ _ _ (@Obj.instAllLegal G κC C) Y q69 :); have q75 := (Plot.app (@legal_hot G κC C κH H qi1 t W q69) q72 :); have q76 := (@legal_auto _ _ _
        (@instAllLegal G κC C κH H qi1 t W X X') a q69 :); have q77 := (Plot.app (Plot.app q73 q74) (Plot.app (Plot.app q75 (qi2 q69)) q76) :); have q78 := (Plot.app (@Plot.app q69 _ _ _ _ _ _ _ (@legal_hot G κC C κH H qi1 t W q69) _ q74)
        (this q69) :); have q79 := (@legal_auto _ _ _ (@instAllLegal G κC C κH H qi1 t W Y Y') b q69 :); have q80 := (@legal_auto _ _ _ (@allLegal G κC C κH H (Roof.double t) W X a.hot) a.root q69 :); have q81 := (@legal_auto _ _ _
        (@allLegal G κC C κH H (Roof.double t) W Y b.hot) b.root q69 :); have q82 := (Plot.app (Plot.app (Plot.app q77 (Plot.app q78 q79)) q80) q81 :); have q83 := (@legal_auto _ _ _ (@Hom.instAllLegal G κC C X Y) f q69 :);
        have q84 := (@legal_auto _ _ _ (@Sub.instAllLegal G κC C X) U q69 :); have q85 := (@legal_auto _ _ _ (@Sub.instAllLegal G κC C Y) V q69 :); (Plot.app (Plot.app (Plot.app (Plot.app q82 q83) q84) q85) q71 :)
      have q88 := @legal_fun (NSA.Obj.El hPrimes) (fun x => Scale.R G) q4 q11 (instLawElInternalSpaceDyn hPrimes) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => refund a.root b.root f U V i) q87
      have q89 := @Tally.Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El hPrimes) q14 (Tally.instSummatorRElReval q15) (fun i => refund a.root b.root f U V i) q88
      have q90 := @Tally.instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q17 q18 _ (@Tally.instSupportCount hPrimes t.pays)
      have q91 := @Scale.instIsStrictOrderedRingR G
      exact @Tally.Sums.along _ _ _ _ _ LE.le false (Tally.Attains.instAscendLe q14 false) _ _ _ _ (Tally.Sums.add _ (Tally.Sums.add _ q19 q30) q46) (Tally.Sums.add _ (Tally.Sums.add _ q57 q68) q89) True.intro q0))
  intro p hp
  have ok := t.only hp
  have s := h.spec ok
  rw [((a.arrow b h pass).spec ok).refund_eq, s.refund_eq_stop,
      red_label, red_label, red_label]
  have k := (pass p ok).grade (b.valid ok).injective
    _ (a.root.red p (f.stop U V)) _ _ (s.pass_le U V)
  have le {A B : (a.hot p).Sub} (h : B ≤ A) : A.leak B = A.dim - B.dim := by
    rw [Sub.leak, inf_of_le_right h]
  rw [le (s.le_stop U V)] at k
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _ _ _
   let q2 := Hom.pass f U V
   let q3 := Sub.leak (Portal.send (b.way p) (red b.root p q2)) (Hom.pass (f' p) (Portal.send (a.way p) (red a.root p U)) (Portal.send (b.way p) (red b.root p V)))
   let q4 := gainAt a U p + gainAt b V p + q3
   let q5 := Hom.stop f U V
   let q6 := Sub.dim (Hom.stop (g p) (red a.root p U) (red b.root p V))
   let q7 := Sub.dim (red a.root p q5)
   let q8 := gainAt a q5 p + gainAt b q2 p + (q6 - q7)
   have q9 := @Scale.instIsStrictOrderedRingR G
   let q10 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q9 }
   let q11 := Cash.Proof.pre (Sub.dim U) (nat_lit 1) Cash.Proof.eps
   let q12 := Cash.Proof.pre (Sub.dim V) (nat_lit 1) Cash.Proof.eps
   have q13 := @Cash.Proof.ajs (Scale.R G) q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)
   have q14 := @Cash.Proof.normAdd _ q10 _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 (Sub.dim U)) (@Cash.Proof.normAtom (Scale.R G) q10 (Sub.dim V)) q13
   have q15 := @Cash.Proof.normAtom (Scale.R G) q10 (Sub.dim q5)
   have q16 := @Cash.Proof.normAtom (Scale.R G) q10 (Sub.dim q2)
   let q17 := Cash.Proof.pre (Sub.dim q5) (nat_lit 1) Cash.Proof.eps
   let q18 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q17
   let q19 := Cash.Proof.pre (Sub.dim q2) (nat_lit 1) Cash.Proof.eps
   let q20 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q19
   have q21 := @Cash.Proof.normAdd _ q10 _ _ _ _ _ q15 q16 (@Cash.Proof.aj (Scale.R G) q10 q18 q20)
   have q22 := @Cash.Proof.cLeaf (Scale.R G) q10 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := @Cash.Proof.cLeaf (Scale.R G) q10 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q24 := @Cash.Proof.both _ q10 _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl (Scale.R G) q10 Cash.Proof.z)
   let q25 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q12) (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q11)
   let q26 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q19
   have q27 := @Cash.Proof.aj (Scale.R G) q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17) (Cash.Proof.node q25 q26)
   have q28 := @Cash.Proof.right1 _ q10 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q10 q25 q26) q27
   have q29 := @Cash.Proof.normSub _ q10 _ _ _ _ _ q14 (@Cash.Proof.normNeg _ q10 _ _ _ q21 q24) q28
   have q30 := @Cash.Proof.certify _ q10 Cash.Proof.Kind.eq _ _ _ q29 (@Hom.dim_stop_pass G κC C X Y f U V)
   have q31 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q10 q17) rfl
   have q32 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q10 q19) rfl
   have q33 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q10 q12) rfl
   have q34 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q10 q11) rfl
   have q35 := @Cash.Proof.aj (Scale.R G) q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
   let q36 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q12) (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q11)
   have q37 := @Cash.Proof.mulL _ q10 _ _ _ _ _ _ (@Cash.Proof.mulL _ q10 _ _ _ _ _ _ q33 q34 q35) q32 (@Cash.Proof.aj (Scale.R G) q10 q36 q20)
   have q38 := @Cash.Proof.aj (Scale.R G) q10 q18 (Cash.Proof.node q36 q20)
   have q39 := @Cash.Proof.heqMul _ q10 _ _ _ q30 (@Cash.Proof.mulL _ q10 _ _ _ _ _ _ q31 q37 q38)
   let q40 := Scale.res G t.bar
   have q41 := @Cash.Proof.preR _ q10 q40 _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q10 q12)
   have q42 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q41 rfl
   have q43 := @Cash.Proof.preR _ q10 q40 _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q10 q11)
   have q44 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q43 rfl
   let q45 := Cash.Proof.pre q40 (nat_lit 1) q12
   let q46 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q45
   let q47 := Cash.Proof.pre q40 (nat_lit 1) q11
   let q48 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q47
   have q49 := @Cash.Proof.mulL _ q10 _ _ _ _ _ _ q42 q44 (@Cash.Proof.ajs (Scale.R G) q10 q46 q48)
   have q50 := @Cash.Proof.preR _ q10 q40 _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q10 q19)
   have q51 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q50 rfl
   let q52 := Cash.Proof.node q48 q46
   let q53 := Cash.Proof.pre q40 (nat_lit 1) q19
   let q54 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q53
   have q55 := @Cash.Proof.mulL _ q10 _ _ _ _ _ _ q49 q51 (@Cash.Proof.ajs (Scale.R G) q10 q52 q54)
   have q56 := @Cash.Proof.preR _ q10 q40 _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q10 q17)
   have q57 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
   let q58 := Cash.Proof.pre q40 (nat_lit 1) q17
   let q59 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q58
   have q60 := @Cash.Proof.aj (Scale.R G) q10 q59 (Cash.Proof.node q54 q52)
   have q61 := @Cash.Proof.heqMul _ q10 _ _ _ q39 (@Cash.Proof.mulL _ q10 _ _ _ _ _ _ q57 q55 q60)
   have q62 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q10 q58) (@Eq.refl Bool true)
   have q63 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q10 q53) (@Eq.refl Bool true)
   have q64 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q10 q47) (@Eq.refl Bool true)
   have q65 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q10 q45) (@Eq.refl Bool true)
   let q66 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q47
   let q67 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q45
   have q68 := @Cash.Proof.mulL _ q10 _ _ _ _ _ _ q64 q65 (@Cash.Proof.aj (Scale.R G) q10 q66 q67)
   let q69 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q53
   let q70 := Cash.Proof.node q66 q67
   have q71 := @Cash.Proof.mulL _ q10 _ _ _ _ _ _ q63 q68 (@Cash.Proof.aj (Scale.R G) q10 q69 q70)
   have q72 := @Cash.Proof.aj (Scale.R G) q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q58) (Cash.Proof.node q69 q70)
   have q73 := @Cash.Proof.heqMul _ q10 _ _ _ q61 (@Cash.Proof.mulL _ q10 _ _ _ _ _ _ q62 q71 q72)
   have q74 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R G) q10 Cash.Proof.eps) rfl
   have q75 := @Cash.Proof.invConst _ q10 _ _ _ (@Cash.Proof.normNat (Scale.R G) q10 2) q74
   have q76 := @Cash.Proof.epsR (Scale.R G) q10 (Cash.Proof.pre q40 1 Cash.Proof.eps)
   have q77 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 1⟩) (⟨3, 0, 1⟩) q76 rfl
   have q78 := @Cash.Proof.epsL (Scale.R G) q10 (Cash.Proof.pre q40 1 Cash.Proof.eps)
   have q79 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q78 rfl
   have q80 := @Cash.Proof.normMul _ q10 _ _ _ _ _ (@Cash.Proof.normNat (Scale.R G) q10 3) (@Cash.Proof.normAtom (Scale.R G) q10 q40) q79
   have q81 := Eq.trans (@Cash.Rules.div_rule (Scale.R G) q10 (3 * q40) 2) (@Cash.Proof.normMul _ q10 _ _ _ _ _ q80 q75 q77)
   have q82 := @Cash.Proof.preL _ q10 q40 _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q10 q11)
   have q83 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨3, 0, 1⟩) (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) q82 rfl
   let q84 := 3 * q40 / 2
   have q85 := @Cash.Proof.normMul (Scale.R G) q10 q84 (Sub.dim U) (Cash.Proof.leaf ⟨3, 0, 1⟩ (Cash.Proof.pre q40 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨3, 0, 1⟩ q47) q81 (@Cash.Proof.normAtom (Scale.R G) q10
     (Sub.dim U)) q83
   have q86 := @Cash.Proof.cLeaf (Scale.R G) q10 q47 (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
   let q87 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 3, d := nat_lit 1 } q47
   have q88 := @Cash.Proof.normNeg (Scale.R G) q10 (q84 * Sub.dim U) (Cash.Proof.leaf ⟨3, 0, 1⟩ q47) q87 q85 q86
   let q89 := Sub.dim (Portal.cross (a.way p) (red a.root p U))
   let q90 := Cash.Proof.pre q89 (nat_lit 1) Cash.Proof.eps
   let q91 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q90
   have q92 := @Cash.Proof.normSub _ q10 _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 q89) q88 (@Cash.Proof.aj (Scale.R G) q10 q91 q87)
   have q93 := @Cash.Proof.preL _ q10 q40 _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q10 q12)
   have q94 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨3, 0, 1⟩) (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) q93 rfl
   have q95 := @Cash.Proof.normMul (Scale.R G) q10 q84 (Sub.dim V) (Cash.Proof.leaf ⟨3, 0, 1⟩ (Cash.Proof.pre q40 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.leaf ⟨3, 0, 1⟩ q45) q81 (@Cash.Proof.normAtom (Scale.R G) q10
     (Sub.dim V)) q94
   have q96 := @Cash.Proof.cLeaf (Scale.R G) q10 q45 (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
   let q97 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 3, d := nat_lit 1 } q45
   have q98 := @Cash.Proof.normNeg (Scale.R G) q10 (q84 * Sub.dim V) (Cash.Proof.leaf ⟨3, 0, 1⟩ q45) q97 q95 q96
   let q99 := Sub.dim (Portal.cross (b.way p) (red b.root p V))
   let q100 := Cash.Proof.pre q99 (nat_lit 1) Cash.Proof.eps
   let q101 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q100
   have q102 := @Cash.Proof.normSub _ q10 _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 q99) q98 (@Cash.Proof.aj (Scale.R G) q10 q101 q97)
   let q103 := Cash.Proof.node q87 q97
   have q104 := @Cash.Proof.left1 _ q10 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q10 q87 q97) (@Cash.Proof.aj (Scale.R G) q10 q91 q103)
   let q105 := Cash.Proof.node q91 q103
   have q106 := @Cash.Proof.right1 _ q10 _ _ _ _ _ q104 (@Cash.Proof.aj (Scale.R G) q10 q101 q105)
   have q107 := @Cash.Proof.normAdd _ q10 _ _ _ _ _ q92 q102 q106
   let q108 := Cash.Proof.pre q3 (nat_lit 1) Cash.Proof.eps
   let q109 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q108
   let q110 := Cash.Proof.node q101 q109
   have q111 := @Cash.Proof.left0 _ q10 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q10 q101 q109) (@Cash.Proof.aj (Scale.R G) q10 q110 q105)
   have q112 := @Cash.Proof.normAdd _ q10 (gainAt a U p + (q99 - q84 * Sub.dim V)) _ _ _ _ q107 (@Cash.Proof.normAtom (Scale.R G) q10 q3) q111
   have q113 := @Cash.Proof.preL _ q10 q40 _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q10 q17)
   have q114 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨3, 0, 1⟩) (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) q113 rfl
   have q115 := @Cash.Proof.normMul (Scale.R G) q10 q84 (Sub.dim q5) (Cash.Proof.leaf ⟨3, 0, 1⟩ (Cash.Proof.pre q40 1 Cash.Proof.eps)) q18 (Cash.Proof.leaf ⟨3, 0, 1⟩ q58) q81 q15 q114
   have q116 := @Cash.Proof.cLeaf (Scale.R G) q10 q58 (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
   let q117 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 3, d := nat_lit 1 } q58
   have q118 := @Cash.Proof.normNeg (Scale.R G) q10 (q84 * Sub.dim q5) (Cash.Proof.leaf ⟨3, 0, 1⟩ q58) q117 q115 q116
   let q119 := Sub.dim (Portal.cross (a.way p) (red a.root p q5))
   let q120 := Cash.Proof.pre q119 (nat_lit 1) Cash.Proof.eps
   let q121 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q120
   have q122 := @Cash.Proof.normSub _ q10 _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 q119) q118 (@Cash.Proof.ajs (Scale.R G) q10 q121 q117)
   have q123 := @Cash.Proof.preL _ q10 q40 _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q10 q19)
   have q124 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨3, 0, 1⟩) (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) q123 rfl
   let q125 := Cash.Proof.leaf { p := nat_lit 3, n := nat_lit 0, d := nat_lit 1 } q53
   have q126 := @Cash.Proof.normMul (Scale.R G) q10 q84 (Sub.dim q2) (Cash.Proof.leaf ⟨3, 0, 1⟩ (Cash.Proof.pre q40 1 Cash.Proof.eps)) q20 q125 q81 q16 q124
   have q127 := @Cash.Proof.cLeaf (Scale.R G) q10 q53 (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
   let q128 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 3, d := nat_lit 1 } q53
   have q129 := @Cash.Proof.normNeg (Scale.R G) q10 (q84 * Sub.dim q2) q125 q128 q126 q127
   let q130 := Sub.dim (Portal.cross (b.way p) (red b.root p q2))
   let q131 := Cash.Proof.pre q130 (nat_lit 1) Cash.Proof.eps
   let q132 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q131
   have q133 := @Cash.Proof.normSub _ q10 _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 q130) q129 (@Cash.Proof.ajs (Scale.R G) q10 q132 q128)
   let q134 := Cash.Proof.node q121 q132
   have q135 := @Cash.Proof.right1 _ q10 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q10 q121 q132) (@Cash.Proof.aj (Scale.R G) q10 q128 q134)
   have q136 := @Cash.Proof.aj (Scale.R G) q10 q117 (Cash.Proof.node q128 q134)
   have q137 := @Cash.Proof.normAdd _ q10 _ _ _ _ _ q122 q133 (@Cash.Proof.left1 _ q10 _ _ _ _ _ q135 q136)
   let q138 := Cash.Proof.pre q7 (nat_lit 1) Cash.Proof.eps
   have q139 := @Cash.Proof.cLeaf (Scale.R G) q10 q138 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q140 := @Cash.Proof.normNeg _ q10 _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 q7) q139
   let q141 := Cash.Proof.pre q6 (nat_lit 1) Cash.Proof.eps
   let q142 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q141
   let q143 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q138
   have q144 := @Cash.Proof.normSub _ q10 _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 q6) q140 (@Cash.Proof.aj (Scale.R G) q10 q142 q143)
   let q145 := Cash.Proof.node q143 q134
   have q146 := @Cash.Proof.left1 _ q10 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q10 q134 q143) (@Cash.Proof.aj (Scale.R G) q10 q128 q145)
   have q147 := @Cash.Proof.aj (Scale.R G) q10 (Cash.Proof.node q117 q142) (Cash.Proof.node q128 q145)
   have q148 := @Cash.Proof.both _ q10 _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q10 q117 q142) q146 q147
   have q149 := @Cash.Proof.normAdd _ q10 (gainAt a q5 p + (q130 - q84 * Sub.dim q2)) _ _ _ _ q137 q144 q148
   have q150 := @Cash.Proof.cLeaf (Scale.R G) q10 q53 (⟨0, 3, 1⟩) (⟨3, 0, 1⟩) rfl
   have q151 := @Cash.Proof.cLeaf (Scale.R G) q10 q138 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q152 := @Cash.Proof.cLeaf (Scale.R G) q10 q120 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q153 := @Cash.Proof.cLeaf (Scale.R G) q10 q131 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q154 := @Cash.Proof.both (Scale.R G) q10 q121 q132 (Cash.Proof.leaf ⟨0, 1, 0⟩ q120) (Cash.Proof.leaf ⟨0, 1, 0⟩ q131) Cash.Proof.z Cash.Proof.z Cash.Proof.z q152 q153 (@Cash.Proof.azl (Scale.R G) q10 Cash.Proof.z)
   have q155 := @Cash.Proof.both _ q10 _ _ _ _ _ _ _ q151 q154 (@Cash.Proof.azl (Scale.R G) q10 Cash.Proof.z)
   have q156 := @Cash.Proof.both _ q10 _ _ _ _ _ _ _ q150 q155 (@Cash.Proof.azl (Scale.R G) q10 Cash.Proof.z)
   have q157 := @Cash.Proof.cLeaf (Scale.R G) q10 q58 (⟨0, 3, 1⟩) (⟨3, 0, 1⟩) rfl
   have q158 := @Cash.Proof.cLeaf (Scale.R G) q10 q141 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q159 := @Cash.Proof.both (Scale.R G) q10 q117 q142 (Cash.Proof.leaf ⟨3, 0, 1⟩ q58) (Cash.Proof.leaf ⟨0, 1, 0⟩ q141) Cash.Proof.z Cash.Proof.z Cash.Proof.z q157 q158 (@Cash.Proof.azl (Scale.R G) q10 Cash.Proof.z)
   have q160 := @Cash.Proof.both _ q10 _ _ _ _ _ _ _ q159 q156 (@Cash.Proof.azl (Scale.R G) q10 Cash.Proof.z)
   let q161 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 3, n := nat_lit 0, d := nat_lit 1 } q58) (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q141)
   let q162 := Cash.Proof.node q101 q161
   have q163 := @Cash.Proof.left0 _ q10 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q10 q101 q161) (@Cash.Proof.aj (Scale.R G) q10 q162 q109)
   let q164 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q138
   let q165 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q120) (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q131)
   let q166 := Cash.Proof.node q87 q164
   let q167 := Cash.Proof.node q165 q97
   have q168 := @Cash.Proof.both _ q10 _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q10 q87 q164) (@Cash.Proof.ajs (Scale.R G) q10 q97 q165) (@Cash.Proof.aj (Scale.R G) q10 q166 q167)
   let q169 := Cash.Proof.node q91 q125
   let q170 := Cash.Proof.node q166 q167
   have q171 := @Cash.Proof.both _ q10 _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q10 q91 q125) q168 (@Cash.Proof.aj (Scale.R G) q10 q169 q170)
   have q172 := @Cash.Proof.aj (Scale.R G) q10 (Cash.Proof.node q162 q109) (Cash.Proof.node q169 q170)
   have q173 := @Cash.Proof.both _ q10 _ _ _ _ _ _ _ q163 q171 q172
   have q174 := @Cash.Proof.normSub _ q10 q4 _ _ _ _ q112 (@Cash.Proof.normNeg _ q10 q8 _ _ q149 q160) q173
   have q176 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 2⟩) (⟨2, 0, 2⟩) (@Cash.Proof.epsR (Scale.R G) q10 q100) (@Eq.refl Bool true)
   have q177 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨3, 0, 1⟩) (⟨2, 0, 2⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q10 q58) rfl
   have q178 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 2⟩) (⟨0, 2, 2⟩) (@Cash.Proof.epsR (Scale.R G) q10 q141) (@Eq.refl Bool true)
   let q179 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 2 } q141
   have q180 := @Cash.Proof.mulL _ q10 _ _ _ _ _ _ q177 q178 (@Cash.Proof.aj (Scale.R G) q10 q59 q179)
   let q181 := Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 2 } q100
   let q182 := Cash.Proof.node q59 q179
   have q183 := @Cash.Proof.mulL _ q10 _ _ _ _ _ _ q176 q180 (@Cash.Proof.aj (Scale.R G) q10 q181 q182)
   have q184 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 2⟩) (⟨2, 0, 2⟩) (@Cash.Proof.epsR (Scale.R G) q10 q108) (@Eq.refl Bool true)
   let q185 := Cash.Proof.node q181 q182
   let q186 := Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 2 } q108
   have q187 := @Cash.Proof.mulL _ q10 _ _ _ _ _ _ q183 q184 (@Cash.Proof.aj (Scale.R G) q10 q185 q186)
   have q188 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨0, 3, 1⟩) (⟨2, 0, 2⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q10 q45) rfl
   have q189 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 2⟩) (⟨0, 2, 2⟩) (@Cash.Proof.epsR (Scale.R G) q10 q120) (@Eq.refl Bool true)
   have q190 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 2⟩) (⟨0, 2, 2⟩) (@Cash.Proof.epsR (Scale.R G) q10 q131) (@Eq.refl Bool true)
   let q191 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 2 } q120
   let q192 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 2 } q131
   have q193 := @Cash.Proof.mulL _ q10 _ _ _ _ _ _ q189 q190 (@Cash.Proof.aj (Scale.R G) q10 q191 q192)
   let q194 := Cash.Proof.node q191 q192
   have q195 := @Cash.Proof.mulL _ q10 _ _ _ _ _ _ q193 q188 (@Cash.Proof.aj (Scale.R G) q10 q194 q46)
   have q196 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨0, 3, 1⟩) (⟨2, 0, 2⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q10 q47) rfl
   have q197 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 2⟩) (⟨2, 0, 2⟩) (@Cash.Proof.epsR (Scale.R G) q10 q138) (@Eq.refl Bool true)
   let q198 := Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 2 } q138
   have q199 := @Cash.Proof.mulL _ q10 _ _ _ _ _ _ q196 q197 (@Cash.Proof.aj (Scale.R G) q10 q48 q198)
   let q200 := Cash.Proof.node q48 q198
   let q201 := Cash.Proof.node q194 q46
   have q202 := @Cash.Proof.mulL _ q10 _ _ _ _ _ _ q199 q195 (@Cash.Proof.aj (Scale.R G) q10 q200 q201)
   have q203 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 2⟩) (⟨2, 0, 2⟩) (@Cash.Proof.epsR (Scale.R G) q10 q90) (@Eq.refl Bool true)
   have q204 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨3, 0, 1⟩) (⟨2, 0, 2⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q10 q53) rfl
   let q205 := Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 2 } q90
   have q206 := @Cash.Proof.mulL _ q10 _ _ _ _ _ _ q203 q204 (@Cash.Proof.aj (Scale.R G) q10 q205 q54)
   let q207 := Cash.Proof.node q205 q54
   let q208 := Cash.Proof.node q200 q201
   have q209 := @Cash.Proof.mulL _ q10 _ _ _ _ _ _ q206 q202 (@Cash.Proof.aj (Scale.R G) q10 q207 q208)
   have q210 := @Cash.Proof.aj (Scale.R G) q10 (Cash.Proof.node q185 q186) (Cash.Proof.node q207 q208)
   have q211 := @Cash.Proof.mulL _ q10 _ _ _ _ _ _ q187 q209 q210
   have q213 := @Cash.Proof.normAdd (Scale.R G) q10 q89 q99 q91 q101 (Cash.Proof.node q101 q91) (@Cash.Proof.normAtom (Scale.R G) q10 q89) (@Cash.Proof.normAtom (Scale.R G) q10 q99) (@Cash.Proof.ajs (Scale.R G) q10 q91 q101)
   have q214 := @Cash.Proof.left0 (Scale.R G) q10 q101 q91 q109 q110 (Cash.Proof.node q110 q91) (@Cash.Proof.aj (Scale.R G) q10 q101 q109) (@Cash.Proof.aj (Scale.R G) q10 q110 q91)
   have q215 := @Cash.Proof.normAdd _ q10 _ _ _ _ _ q213 (@Cash.Proof.normAtom (Scale.R G) q10 q3) q214
   have q216 := @Cash.Proof.cLeaf (Scale.R G) q10 q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q217 := @Cash.Proof.cLeaf (Scale.R G) q10 q100 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q218 := @Cash.Proof.cLeaf (Scale.R G) q10 q108 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q219 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q100
   let q220 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q108
   have q221 := @Cash.Proof.both (Scale.R G) q10 q101 q109 q219 q220 Cash.Proof.z Cash.Proof.z Cash.Proof.z q217 q218 (@Cash.Proof.azl (Scale.R G) q10 Cash.Proof.z)
   have q222 := @Cash.Proof.both _ q10 _ _ _ _ _ _ _ q221 q216 (@Cash.Proof.azl (Scale.R G) q10 Cash.Proof.z)
   have q223 := @Cash.Proof.normAdd _ q10 _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 q119) (@Cash.Proof.normAtom (Scale.R G) q10 q130) (@Cash.Proof.aj (Scale.R G) q10 q121 q132)
   have q224 := @Cash.Proof.right1 (Scale.R G) q10 q142 q143 q134 q145 (Cash.Proof.node q142 q145) (@Cash.Proof.ajs (Scale.R G) q10 q134 q143) (@Cash.Proof.aj (Scale.R G) q10 q142 q145)
   have q225 := @Cash.Proof.normAdd _ q10 _ _ _ _ _ q223 q144 q224
   let q226 := Cash.Proof.node q219 q142
   have q227 := @Cash.Proof.right0 _ q10 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q10 q142 q219) (@Cash.Proof.aj (Scale.R G) q10 q226 q220)
   let q228 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q90
   have q229 := @Cash.Proof.aj (Scale.R G) q10 (Cash.Proof.node q226 q220) (Cash.Proof.node q228 q145)
   have q230 := @Cash.Proof.both _ q10 _ _ _ _ _ _ _ q227 (@Cash.Proof.ajs (Scale.R G) q10 q145 q228) q229
   have q231 := @Cash.Proof.normSub _ q10 _ _ _ _ _ q225 (@Cash.Proof.normNeg _ q10 _ _ _ q215 q222) q230
   have q232 := @Cash.Proof.certify _ q10 Cash.Proof.Kind.ge _ _ _ q231 k
   have q233 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 2⟩) (⟨0, 2, 2⟩) (@Cash.Proof.epsR (Scale.R G) q10 q90) rfl
   have q234 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 2⟩) (⟨0, 2, 2⟩) (@Cash.Proof.epsR (Scale.R G) q10 q138) rfl
   have q235 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 2⟩) (⟨2, 0, 2⟩) (@Cash.Proof.epsR (Scale.R G) q10 q120) rfl
   have q236 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 2⟩) (⟨2, 0, 2⟩) (@Cash.Proof.epsR (Scale.R G) q10 q131) rfl
   let q237 := Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 2 } q120
   let q238 := Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 2 } q131
   have q239 := @Cash.Proof.mulL _ q10 _ _ _ _ _ _ q235 q236 (@Cash.Proof.aj (Scale.R G) q10 q237 q238)
   let q240 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 2 } q138
   let q241 := Cash.Proof.node q237 q238
   have q242 := @Cash.Proof.mulL _ q10 _ _ _ _ _ _ q234 q239 (@Cash.Proof.aj (Scale.R G) q10 q240 q241)
   let q243 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 2 } q90
   let q244 := Cash.Proof.node q240 q241
   have q245 := @Cash.Proof.mulL _ q10 _ _ _ _ _ _ q233 q242 (@Cash.Proof.aj (Scale.R G) q10 q243 q244)
   have q246 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 2⟩) (⟨0, 2, 2⟩) (@Cash.Proof.epsR (Scale.R G) q10 q108) rfl
   have q247 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 2⟩) (⟨0, 2, 2⟩) (@Cash.Proof.epsR (Scale.R G) q10 q100) rfl
   have q248 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 2⟩) (⟨2, 0, 2⟩) (@Cash.Proof.epsR (Scale.R G) q10 q141) rfl
   let q249 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 2 } q100
   let q250 := Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 2 } q141
   have q251 := @Cash.Proof.mulL _ q10 _ _ _ _ _ _ q247 q248 (@Cash.Proof.aj (Scale.R G) q10 q249 q250)
   let q252 := Cash.Proof.node q249 q250
   let q253 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 2 } q108
   have q254 := @Cash.Proof.mulL _ q10 _ _ _ _ _ _ q251 q246 (@Cash.Proof.aj (Scale.R G) q10 q252 q253)
   have q255 := @Cash.Proof.aj (Scale.R G) q10 (Cash.Proof.node q252 q253) (Cash.Proof.node q243 q244)
   have q256 := @Cash.Proof.mulL _ q10 _ _ _ _ _ _ q254 q245 q255
   have q257 := @Cash.Proof.hmul _ q10 _ _ _ _ _ q232 (@Cash.Proof.hpos (Scale.R G) q10 (⟨2, 0, 2⟩) rfl) q256
   have q258 := @Cash.Proof.cLeaf (Scale.R G) q10 q100 (⟨2, 0, 2⟩) (⟨0, 2, 2⟩) rfl
   have q259 := @Cash.Proof.cLeaf (Scale.R G) q10 q141 (⟨0, 2, 2⟩) (⟨2, 0, 2⟩) rfl
   have q260 := @Cash.Proof.left1 (Scale.R G) q10 q59 q179 q250 Cash.Proof.z q59 q259 (@Cash.Proof.azr (Scale.R G) q10 q59)
   have q261 := @Cash.Proof.both (Scale.R G) q10 q181 q182 q249 q250 Cash.Proof.z q59 q59 q258 q260 (@Cash.Proof.azl (Scale.R G) q10 q59)
   have q262 := @Cash.Proof.cLeaf (Scale.R G) q10 q108 (⟨2, 0, 2⟩) (⟨0, 2, 2⟩) rfl
   have q263 := @Cash.Proof.both (Scale.R G) q10 q185 q186 q252 q253 q59 Cash.Proof.z q59 q261 q262 (@Cash.Proof.azr (Scale.R G) q10 q59)
   have q264 := @Cash.Proof.cLeaf (Scale.R G) q10 q90 (⟨2, 0, 2⟩) (⟨0, 2, 2⟩) rfl
   have q265 := @Cash.Proof.left0 (Scale.R G) q10 q205 q54 q243 Cash.Proof.z q54 q264 (@Cash.Proof.azl (Scale.R G) q10 q54)
   have q266 := @Cash.Proof.cLeaf (Scale.R G) q10 q138 (⟨2, 0, 2⟩) (⟨0, 2, 2⟩) rfl
   have q267 := @Cash.Proof.left1 (Scale.R G) q10 q48 q198 q240 Cash.Proof.z q48 q266 (@Cash.Proof.azr (Scale.R G) q10 q48)
   have q268 := @Cash.Proof.cLeaf (Scale.R G) q10 q120 (⟨0, 2, 2⟩) (⟨2, 0, 2⟩) rfl
   have q269 := @Cash.Proof.cLeaf (Scale.R G) q10 q131 (⟨0, 2, 2⟩) (⟨2, 0, 2⟩) rfl
   have q270 := @Cash.Proof.both (Scale.R G) q10 q191 q192 q237 q238 Cash.Proof.z Cash.Proof.z Cash.Proof.z q268 q269 (@Cash.Proof.azl (Scale.R G) q10 Cash.Proof.z)
   have q271 := @Cash.Proof.left0 (Scale.R G) q10 q194 q46 q241 Cash.Proof.z q46 q270 (@Cash.Proof.azl (Scale.R G) q10 q46)
   have q272 := @Cash.Proof.both (Scale.R G) q10 q200 q201 q240 q241 q48 q46 q52 q267 q271 (@Cash.Proof.aj (Scale.R G) q10 q48 q46)
   have q273 := @Cash.Proof.both (Scale.R G) q10 q207 q208 q243 q244 q54 q52 (Cash.Proof.node q54 q52) q265 q272 (@Cash.Proof.aj (Scale.R G) q10 q54 q52)
   have q274 := @Cash.Proof.both _ q10 _ _ _ _ _ _ _ q263 q273 q60
   have q276 := @Cash.Proof.cLeaf (Scale.R G) q10 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q277 := @Cash.Proof.cLeaf (Scale.R G) q10 q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q278 := @Cash.Proof.cLeaf (Scale.R G) q10 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q279 := @Cash.Proof.cLeaf (Scale.R G) q10 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q280 := @Cash.Proof.both (Scale.R G) q10 q66 q67 q48 q46 Cash.Proof.z Cash.Proof.z Cash.Proof.z q278 q279 (@Cash.Proof.azl (Scale.R G) q10 Cash.Proof.z)
   have q281 := @Cash.Proof.both (Scale.R G) q10 q69 q70 q54 q52 Cash.Proof.z Cash.Proof.z Cash.Proof.z q277 q280 (@Cash.Proof.azl (Scale.R G) q10 Cash.Proof.z)
   have q282 := @Cash.Proof.both (Scale.R G) q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q58) (Cash.Proof.node q69 q70) q59 (Cash.Proof.node q54 q52) Cash.Proof.z Cash.Proof.z Cash.Proof.z q276 q281 (@Cash.Proof.azl (Scale.R G) q10 Cash.Proof.z)
   have q284 := fun (q1 : ¬q4 ≤ q8) => have q175 := (@Cash.Proof.certify _ q10 Cash.Proof.Kind.gt _ _ _ q174 (Cash.Proof.negLE _ _ _ q1) :); have q212 := (@Cash.Proof.hmul _ q10 _ _ _ _ _ q175 (@Cash.Proof.hpos (Scale.R G) q10
     (⟨2, 0, 2⟩) rfl) q211 :); have q275 := (@Cash.Proof.hadd _ q10 Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q212 q257 q274 :); have q283 := (@Cash.Proof.hadd _ q10 _ Cash.Proof.Kind.gt _ _ _ q73 q275 q282 :);
     (@Cash.Proof.hfalse _ q10 q283 :)
   exact Classical.byContradiction q284)

omit [W.IsFree] in
theorem mod_root_mark (U : X.Sub)
    (hu : t.h.Mod (a.label.mark U)) :
    t.h.Mod (a.root.mark U) := by
  rw [mark_label] at hu
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (mark a.root U)
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.one q4
   let q8 := Tropic.Step.two q4
   have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2) fun h => q2 + Scale.R.val (gain a U))) (Tropic.fork q4 3 (fun h => Scale.R.val (gain a U))
     (Tropic.fork q4 4 (fun h => Scale.v t.h) fun h => Tropic.Step.cost q4 (Scale.v t.h))) }) 1 q2 7 rfl rfl
   have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2) fun h => q2 + Scale.R.val (gain a U))) (Tropic.fork q4 3 (fun h => Scale.R.val (gain a U))
     (Tropic.fork q4 4 (fun h => Scale.v t.h) fun h => Tropic.Step.cost q4 (Scale.v t.h))) }) 3 (Scale.R.val (gain a U)) 7 rfl rfl
   have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2) fun h => q2 + Scale.R.val (gain a U))) (Tropic.fork q4 3 (fun h => Scale.R.val (gain a U))
     (Tropic.fork q4 4 (fun h => Scale.v t.h) fun h => Tropic.Step.cost q4 (Scale.v t.h))) }) 2 (q2 + Scale.R.val (gain a U)) 7 rfl rfl
   have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (@Eq.refl (Hy ℝ) (q2 + Scale.R.val (gain a U)))
   have q13 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q12)
   have q15 := @mod_gain _ _ _ _ _ _ _ _ X X' (@Graded.toSound _ _ _ _ _ _ _ qi2) a U
   have q17 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2) fun h => q2 + Scale.R.val (gain a U))) (Tropic.fork q4 3 (fun h => Scale.R.val (gain a U))
     (Tropic.fork q4 4 (fun h => Scale.v t.h) fun h => Tropic.Step.cost q4 (Scale.v t.h))) }) 0 q5 7 rfl rfl
   have q18 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v t.h) (Scale.v t.r))
   have q20 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Scale.v t.h) (Scale.v t.r))
   have q23 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v t.r) (Scale.v t.h) q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Roof.gaps_r G t)))
   have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q17)) _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 7 rfl rfl) (@Tropic.Mag.leftMark q4 _ _ _ q18)) _
     (@Tropic.Mag.weak q4 _ _ q8 _ _ (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 5 _ 7 rfl rfl) (@Tropic.Step.cost_lb q4 _) (@Tropic.Step.cmp_z q4 _ _ q5 q23) q20))
   have q34 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2) fun h => q2 + Scale.R.val (gain a U))) (Tropic.fork q4 3 (fun h => Scale.R.val (gain a U))
     (Tropic.fork q4 4 (fun h => Scale.v t.h) fun h => Tropic.Step.cost q4 (Scale.v t.h))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q36 := fun (q1 : ¬Scale.Mod t.h q2) => have q6 := (Tropic.Step.cmp_link q4 (Scale.v G) q2 q5 (@Scale.R.mod G (mark a.root U)) (Tropic.Step.cmp_z q4 (Scale.v t.h) q2 q5 q1) :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _
     (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) q23 q6 _ q24 (@Tropic.checked q4 _ _ 7 rfl rfl) :); have q27 := (fun (q14 : Tropic.Cmp q4 q8 q2 (Scale.R.val (gain a U))) => have q16 := (Tropic.Step.cmp_link _ _ _ _ q14 (Tropic.Step.cmp_z q4
     (Scale.v t.h) q2 q5 q1) :); have q19 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q17 q15 q16 (Tropic.Mag.rightMark _ _ _ _ q18) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q9 _ _ q10 q14 (Tropic.Step.cmp_z q4
     (Scale.v t.h) q2 q5 q1) q20 :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) _ _ q9 q1 q6 _ (Tropic.Mag.plus _ _ _ _ q19 _ q21) (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q22 q25) :) :); have q30 := (fun (q7 : ¬Tropic.Cmp q4 q8 q2 (q2 + Scale.R.val (gain a U))) => have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3))
     (Tropic.Lin.ofSmall _ _ false _ false _ _ q10 q27) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q11 q7) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) _
     (Tropic.Lin.plus _ _ _ _ _ q13 _ q28) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q4 (Scale.v t.h) q2 q5 q1) :) :); have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (Tropic.Step.cmp_z q4
     (Scale.v t.h) q2 q5 q1) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q17 hu q31 (Tropic.Mag.rootMark q4 (Scale.v t.h)) :); have q33 := (Tropic.Mag.plus _ _ _ _ q32 _ (@Tropic.Mag.weak q4 _ _ q8 q2 _ q9 _ _ q11
     (Classical.byContradiction q30) (Tropic.Step.cmp_z q4 (Scale.v t.h) q2 q5 q1) (@Tropic.Mag.twoMark q4 _)) :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q9 q1 q6 _ q33 q34 :); (Tropic.Mag.finish _ _ q35 :)
   exact Classical.byContradiction q36)

end Cover

instance : W.modified.Graded where
  grade_mark := by
    intro X Y X' Y' a b f f'
    induction a using Cover.ind with | label a =>
    induction b using Cover.ind with | label b =>
    intro h U V hu hv
    obtain ⟨g,hg,hp⟩ := (a.arrow_label b).mp h
    have up := Graded.grade_mark hg U V (a.mod_root_mark U hu) (b.mod_root_mark V hv)
    simp only [Cover.mark_label]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _ _ _ qi2 qi3
     let q2 := Scale.R.val (mark a.root U + Cover.gain a U) + Scale.R.val (mark b.root V + Cover.gain b V) + Scale.R.val (rebate (Cover.label a) (Cover.label b) f U V)
     let q3 := Scale.R.val (mark a.root (Hom.stop f U V) + Cover.gain a (Hom.stop f U V)) + Scale.R.val (mark b.root (Hom.pass f U V) + Cover.gain b (Hom.pass f U V))
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := q2 - q3
     let q8 := max q7 0
     let q9 := Tropic.Op.sub q6 q8 (Tropic.Step.zero q6)
     let q10 : (Tropic.Basis q6) := { base := 67, env := Tropic.fork q6 16 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => max (Scale.R.val (mark a.root U) + Scale.R.val (mark b.root V) + Scale.R.val
                                        (rebate a.root b.root f U V) - (Scale.R.val (mark a.root (Hom.stop f U V)) + Scale.R.val (mark b.root (Hom.pass f U V)))) 0) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h => q9))
                                        (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val (mark a.root U)) fun h => Scale.R.val (Cover.gain a U)) (Tropic.fork q6 6 (fun h => Scale.R.val (mark a.root U) + Scale.R.val
                                        (Cover.gain a U)) fun h => Scale.R.val (mark b.root V)))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.R.val (Cover.gain b V)) fun h => Scale.R.val
                                        (mark b.root V) + Scale.R.val (Cover.gain b V)) (Tropic.fork q6 10 (fun h => Scale.R.val (mark a.root U + Cover.gain a U) + Scale.R.val (mark b.root V + Cover.gain b V)) fun h => Scale.R.val (rebate
                                        (Cover.label a) (Cover.label b) f U V))) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q2) fun h => Scale.R.val (mark a.root (Hom.stop f U V))) (Tropic.fork q6 14 (fun h => Scale.R.val (Cover.gain a
                                        (Hom.stop f U V))) (Tropic.fork q6 15 (fun h => Scale.R.val (mark a.root (Hom.stop f U V)) + Scale.R.val (Cover.gain a (Hom.stop f U V))) fun h => Scale.R.val (mark b.root (Hom.pass f U V)))))))
                                        (Tropic.fork q6 24 (Tropic.fork q6 20 (Tropic.fork q6 18 (Tropic.fork q6 17 (fun h => Scale.R.val (Cover.gain b (Hom.pass f U V))) fun h => Scale.R.val (mark b.root (Hom.pass f U V)) + Scale.R.val
       (Cover.gain b (Hom.pass f U V))) (Tropic.fork q6 19 (fun h => q3) fun h => q7)) (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Tropic.Op.sub q6 q8 q7) fun h => Tropic.Step.zero q6) (Tropic.fork q6 23 (fun h => Scale.R.val
       (mark a.root U) + Scale.R.val (mark b.root V)) fun h => Scale.R.val (rebate a.root b.root f U V)))) (Tropic.fork q6 28 (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => Scale.R.val (mark a.root U) + Scale.R.val
       (mark b.root V) + Scale.R.val (rebate a.root b.root f U V)) fun h => Scale.R.val (mark a.root (Hom.stop f U V)) + Scale.R.val (mark b.root (Hom.pass f U V))) (Tropic.fork q6 27 (fun h => Scale.R.val (mark a.root U) + Scale.R.val
       (mark b.root V) + Scale.R.val (rebate a.root b.root f U V) - (Scale.R.val (mark a.root (Hom.stop f U V)) + Scale.R.val (mark b.root (Hom.pass f U V)))) fun h => Tropic.Op.sub q6 (max (Scale.R.val (mark a.root U) + Scale.R.val
       (mark b.root V) + Scale.R.val (rebate a.root b.root f U V) - (Scale.R.val (mark a.root (Hom.stop f U V)) + Scale.R.val (mark b.root (Hom.pass f U V)))) 0) (Scale.R.val (mark a.root U) + Scale.R.val (mark b.root V) + Scale.R.val
       (rebate a.root b.root f U V) - (Scale.R.val (mark a.root (Hom.stop f U V)) + Scale.R.val (mark b.root (Hom.pass f U V)))))) (Tropic.fork q6 30 (Tropic.fork q6 29 (fun h => Scale.R.val (Cover.gain a U) + Scale.R.val (Cover.gain b V))
       fun h => Scale.R.val (Cover.gain a U + Cover.gain b V) + Scale.R.val (rebate (Cover.label a) (Cover.label b) f U V)) (Tropic.fork q6 31 (fun h => Scale.R.val (Cover.gain a (Hom.stop f U V)) + Scale.R.val (Cover.gain b
       (Hom.pass f U V))) (Tropic.fork q6 32 (fun h => Scale.R.val (Cover.gain a (Hom.stop f U V) + Cover.gain b (Hom.pass f U V)) + Scale.R.val (rebate a.root b.root f U V)) fun h => Tropic.Op.sub q6 (Scale.R.val
       (Cover.gain a U + Cover.gain b V) + Scale.R.val (rebate (Cover.label a) (Cover.label b) f U V)) (Scale.R.val (Cover.gain a (Hom.stop f U V) + Cover.gain b (Hom.pass f U V)) + Scale.R.val (rebate a.root b.root f U V))))))) }
     have q11 := Tropic.spot_intro q6 q10 10 (Scale.R.val (mark a.root U + Cover.gain a U) + Scale.R.val (mark b.root V + Cover.gain b V)) 67 rfl rfl
     have q12 := Tropic.spot_intro q6 q10 11 (Scale.R.val (rebate (Cover.label a) (Cover.label b) f U V)) 67 rfl rfl
     have q13 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ (Tropic.spot_intro q6 q10 12 q2 67 rfl rfl) (@Eq.refl (Hy ℝ) q2)
     have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 13 _ 67 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 14 _ 67 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 15 _ 67 rfl rfl) rfl)
     have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 6 _ 67 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 9 _ 67 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 10 _ 67 rfl rfl) rfl) _
       (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
     have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 4 _ 67 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 _ 67 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 6 _ 67 rfl rfl) rfl) _
       (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 7 _ 67 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 8 _ 67 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 9 _ 67 rfl rfl) rfl)) _ q15
     have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 16 _ 67 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 17 _ 67 rfl rfl) _ _
       (@Tropic.spot_intro q6 q10 18 _ 67 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 15 _ 67 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 18 _ 67 rfl rfl) q3 _
       (@Tropic.spot_intro q6 q10 19 q3 67 rfl rfl) rfl))
     have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 21 _ 67 rfl rfl) q7 _ (@Tropic.spot_intro q6 q10 20 q7 67 rfl rfl) q8 _ (@Tropic.spot_intro q6 q10 2 q8 67 rfl rfl)
       (@Tropic.Op.subRow q6 q8 q7)) _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 q9 _ (@Tropic.spot_intro q6 q10 3 q9 67 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 22 _ 67 rfl rfl) q8 _ (@Tropic.spot_intro q6 q10 2 q8 67 rfl rfl)
       (@Tropic.Op.subRow q6 q8 _)))
     have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 q7 _ (@Tropic.spot_intro q6 q10 20 q7 67 rfl rfl) q3 _ (@Tropic.spot_intro q6 q10 19 q3 67 rfl rfl) q2 _
       (Tropic.spot_intro q6 q10 12 q2 67 rfl rfl) (@Tropic.Op.subRow q6 q2 q3))) _ q18
     have q20 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)
     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 4 _ 67 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 7 _ 67 rfl rfl) _ _
       (@Tropic.spot_intro q6 q10 23 _ 67 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 23 _ 67 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 24 _ 67 rfl rfl) _ _
       (@Tropic.spot_intro q6 q10 25 _ 67 rfl rfl) rfl))
     have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 27 _ 67 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 26 _ 67 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 25 _ 67 rfl rfl) (@Tropic.Op.subRow q6 _ _)) _
       (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 28 _ 67 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 27 _ 67 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 0 _ 67 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
     have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 13 _ 67 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 16 _ 67 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 26 _ 67 rfl rfl) rfl) _ q22
     have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 5 _ 67 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 8 _ 67 rfl rfl) _ _
       (@Tropic.spot_intro q6 q10 29 _ 67 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 29 _ 67 rfl rfl) _ _ q12 _ _ (@Tropic.spot_intro q6 q10 30 _ 67 rfl rfl) rfl))
     have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 14 _ 67 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 17 _ 67 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 31 _ 67 rfl rfl) rfl) _
       (@Tropic.Lin.rzPlus q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 31 _ 67 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 24 _ 67 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 32 _ 67 rfl rfl) rfl) _ (@Tropic.Lin.radd q6 q10 _ _
       (@Tropic.spot_intro q6 q10 33 _ 67 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 32 _ 67 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 30 _ 67 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
     have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q21 _ q23) _ (Tropic.Lin.rzPlus _ _ _ q24 _ q25)
     have q27 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q26)
     have q28 := Tropic.spot_intro q6 q10 22 (Tropic.Step.zero q6) 67 rfl rfl
     have q29 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
     let q32 := Tropic.Step.two q6
     have q33 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 q9 _ (@Tropic.spot_intro q6 q10 3 q9 67 rfl rfl) _ _ q28 q8 _ (Tropic.spot_intro q6 q10 2 q8 67 rfl rfl) (@Tropic.Op.subRow q6 q8 _)))
     have q47 := Tropic.spot_intro q6 q10 33 (Tropic.Op.sub q6 (Scale.R.val (Cover.gain a U + Cover.gain b V) + Scale.R.val (rebate (Cover.label a) (Cover.label b) f U V)) (Scale.R.val (Cover.gain a (Hom.stop f U V) + Cover.gain b
       (Hom.pass f U V)) + Scale.R.val (rebate a.root b.root f U V))) 67 rfl rfl
     have q48 := @Iff.mp (Scale.R.val (Cover.gain a U + Cover.gain b V + rebate (Cover.label a) (Cover.label b) f U V) ≤ Scale.R.val (Cover.gain a (Hom.stop f U V) + Cover.gain b (Hom.pass f U V) + rebate a.root b.root f U V))
       (Tropic.Good q6 true true (Tropic.Op.sub q6 (Scale.R.val (Cover.gain a U + Cover.gain b V) + Scale.R.val (rebate (Cover.label a) (Cover.label b) f U V)) (Scale.R.val (Cover.gain a (Hom.stop f U V) + Cover.gain b
       (Hom.pass f U V)) + Scale.R.val (rebate a.root b.root f U V)))) (@Tropic.Op.leSub q6 _ _) (@Iff.mp _ _ (@RTrop.le G _ _) (@Cover.grade_gain G κC C κH H _ t W X Y X' Y' qi2 qi3 a b f f' g hg hp U V))
     have q49 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q6 q10 28 _ 67 rfl rfl) (@Tropic.Op.maxX q6 _ _)
     have q50 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 67 28)) q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 33))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q47 q48)
     have q61 := Tropic.spot_intro q6 q10 1 (Tropic.Step.one q6) 67 rfl rfl
     have q64 := Tropic.spot_intro q6 q10 0 (max (Scale.R.val (mark a.root U) + Scale.R.val (mark b.root V) + Scale.R.val (rebate a.root b.root f U V) - (Scale.R.val (mark a.root (Hom.stop f U V)) + Scale.R.val (mark b.root
       (Hom.pass f U V)))) 0) 67 rfl rfl
     have q65 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v t.h) (Tropic.Step.one q6) (max (Scale.R.val (mark a.root U) + Scale.R.val (mark b.root V) + Scale.R.val (rebate a.root b.root f U V) - (Scale.R.val (mark a.root
       (Hom.stop f U V)) + Scale.R.val (mark b.root (Hom.pass f U V)))) 0)) (@Iff.refl _) up
     have q66 := Tropic.checked q6 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 3))))))) 67 rfl rfl
     have q68 := fun (q1 : ¬AlmostLE (Scale.v t.h) q2 q3) => have q37 := (fun (q36 : ¬Tropic.Cmp q6 (Scale.v t.h) (Tropic.Step.one q6) q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q36) :); have q38 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q37) (@Tropic.Step.cmp_z q6 _ _ _ (@Iff.mp _ _ (@Iff.refl _) up)) :); have q40 := (fun (q31 : ¬Tropic.Cmp q6 q32 q8 q9) => have q34 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q6 q10 3 q9 67 rfl rfl) q31 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 67 22)) (Tropic.Lin.ofGood _ _ false q8 false _ _ q28 rfl) (Tropic.Pack.spot (Nat.pow 67 3)) q34 :);
       (Tropic.Lin.finish q6 q10 false q8 false (Tropic.Pack.spot (Nat.pow 67 2)) (Tropic.spot_intro q6 q10 2 q8 67 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 3))
       (Tropic.Pack.spot (Nat.pow 67 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 22)) (Tropic.Pack.spot (Nat.pow 67 3)))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q35) 0
       (@Tropic.checked q6 q10 _ 67 rfl rfl) q38 :) :); have q43 := (fun (q30 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q8 q7)) => have q41 := (Tropic.Op.maxComp q6 q7 (Tropic.Step.zero q6) q30 :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q40) q38 q41 :) :); have q44 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q43) :); have q45 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q6 q10 21 _ 67 rfl rfl) q44 :);
       have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 67 22)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q28 q29) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 21))) q45 :); have q56 := (fun (q53 : Tropic.Good q6 true true q9) =>
       have q54 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q6 q7 (Tropic.Step.zero q6)) q53 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q38 q54 :) :); have q58 := (fun (q4 : ¬Tropic.Promo q6 true q9 (max
       (Scale.R.val (mark a.root U) + Scale.R.val (mark b.root V) + Scale.R.val (rebate a.root b.root f U V) - (Scale.R.val (mark a.root (Hom.stop f U V)) + Scale.R.val (mark b.root (Hom.pass f U V)))) 0)) =>
       have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 0))) (@Tropic.Lin.ofNotPromo q6 q10 q9 _ _ _ (@Tropic.spot_intro q6 q10 0 _ 67 rfl rfl) q4) _ q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q27 _ q46) _ q51 :); (Tropic.Lin.finish q6 q10 true q9 true (Tropic.Pack.spot (Nat.pow 67 3)) (@Tropic.spot_intro q6 _ 3 q9 67 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 4)) (Tropic.Pack.spot (Nat.pow 67 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 6)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 7)) (Tropic.Pack.spot (Nat.pow 67 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 6))
       (Tropic.Pack.spot (Nat.pow 67 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 10)) (Tropic.Pack.spot (Nat.pow 67 11))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 67 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 13)) (Tropic.Pack.spot (Nat.pow 67 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 15))))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 16)) (Tropic.Pack.spot (Nat.pow 67 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 18)))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 15)) (Tropic.Pack.spot (Nat.pow 67 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 19)))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 20)) (Tropic.Pack.spot (Nat.pow 67 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 67 21)) (Tropic.Pack.spot (Nat.pow 67 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 3)) (Tropic.Pack.spot
       (Nat.pow 67 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 2))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 4))
       (Tropic.Pack.spot (Nat.pow 67 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 23))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 23)) (Tropic.Pack.spot (Nat.pow 67 24))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 67 25)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 13)) (Tropic.Pack.spot (Nat.pow 67 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 26))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 27)) (Tropic.Pack.spot (Nat.pow 67 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 25)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 67 28)) (Tropic.Pack.spot (Nat.pow 67 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 0)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 67 5)) (Tropic.Pack.spot (Nat.pow 67 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 29))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 29)) (Tropic.Pack.spot
       (Nat.pow 67 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 30)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 14)) (Tropic.Pack.spot (Nat.pow 67 17))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 67 31)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 31)) (Tropic.Pack.spot (Nat.pow 67 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 32))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 33)) (Tropic.Pack.spot (Nat.pow 67 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 30))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 22))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 28)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 67 33)))))) q52 0 (@Tropic.checked q6 q10 _ 67 rfl rfl) q56 :) :); have q59 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q58) :); have q60 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q40) q38 :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _ q61 _ _ (Tropic.spot_intro q6 q10 2 q8 67 rfl rfl) (Classical.byContradiction q37) (@Tropic.Step.cmp_z q6 _ _ _ (@Iff.mp _ _ (@Iff.refl _) up))
       (Tropic.Mag.rootMark q6 (Scale.v t.h)) :); have q63 := (Tropic.Mag.plus _ _ _ _ q62 _ (@Tropic.Mag.plus q6 q10 _ _ (@Tropic.Mag.weak q6 q10 _ q32 q8 _ (Tropic.spot_intro q6 q10 2 q8 67 rfl rfl) q9 _
       (Tropic.spot_intro q6 q10 3 q9 67 rfl rfl) (Classical.byContradiction q40) q38 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q10 _ q32 q9 _ (Tropic.spot_intro q6 q10 3 q9 67 rfl rfl) _ _
       (@Tropic.spot_intro q6 q10 0 _ 67 rfl rfl) q59 q60 (@Tropic.Mag.twoMark q6 _))) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ q64 _ _ q61 q65 (Tropic.Step.cmp_link _ q32 _ _ q59 q60) _ q63 q66 :); (Tropic.Mag.finish _ _ q67 :)
     exact Classical.byContradiction q68)

namespace Cover

variable (a : Cover W X X')
variable (Q : ∀ p, Portal (a.hot p) (Y' p))
  (hy : Legal Y') (hq : Legal Q)
  (v : ∀ {p}, p ∈ t.primes → (Q p).Valid (G.res t.bar))

abbrev recut : Cover W X Y' :=
  ⟨a.hot,a.root,Q,hy,hq,v⟩

theorem shrink [C.Compact] (i : ∀ p, Y' p ⟶ₕ X' p) (hi : Legal i)
    (h : ∀ p ∈ t.primes, (Q p).Maps (a.way p) (Hom.id _) (i p)) :
    a.label.Shrink (a.recut Q hy hq v).label i := by
  let b := a.recut Q hy hq v
  refine (b.arrow a a.root.arrow_id h).shrink hi ?_
  have : Legal X' := a.legal_out
  have e : a.gain ⊤ - b.gain ⊤ = a.label.fee i ⊤ := by
    unfold gain fee
    (suffices q0 : ∀ i_1 ∈ t.pays, gainAt a ⊤ i_1 - gainAt b ⊤ i_1 = wear (label a) i ⊤ i_1 from (by
        rename_i qi1 _ _ _
        set_option backward.isDefEq.respectTransparency false in
        have q9 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El hPrimes) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (@Obj.instAllLegal G κC C) X q1 :); have q5 := (Plot.app (@legal_gainAt G κC C κH H qi1 t W q1) q4 :);
          have q6 := (@legal_auto _ _ _ (@instAllLegal G κC C κH H qi1 t W X X') a q1 :); have q7 := (@legal_auto _ _ _ (@Sub.instAllLegal G κC C X) ⊤ q1 :); have q8 := (Plot.app (Plot.app (Plot.app q5 (this q1)) q6) q7 :);
          (Plot.app q8 q3 :)
        let q10 : (Space.{1}) := Space.witness (internalSpace Dyn)
        have q11 := @legal_fun (NSA.Obj.El hPrimes) (fun x => Scale.R G) (internalSpace Dyn) q10 (instLawElInternalSpaceDyn hPrimes) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => gainAt a ⊤ i) q9
        have q12 := @Roof.pays_light G t
        have q13 := @Scale.Small.testable _ _ (@Scale.light_small _ _ _ (@Roof.pays_small G t))
        have q14 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q13
        have q15 := @Scale.instModMassCountOfLight _ _ _ q12
        have q16 := @Tally.Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El hPrimes) (Scale.sumOn t.pays) (Tally.instSummatorRElReval (HMeasure.count t.pays)) (fun i => gainAt a ⊤ i) q11
        have q25 := fun (q17 : Probe) (q18 : NSA.Obj.El q17.obj → NSA.Obj.El hPrimes) (q19 : Plot q18) => have q20 := (@legal_auto _ _ _ (@Obj.instAllLegal G κC C) X q17 :); have q21 := (Plot.app
          (@legal_gainAt G κC C κH H qi1 t W q17) q20 :); have q22 := (@legal_auto _ _ _ (@instAllLegal G κC C κH H qi1 t W X Y') b q17 :); have q23 := (@legal_auto _ _ _ (@Sub.instAllLegal G κC C X) ⊤ q17 :); have q24 := (Plot.app
          (Plot.app (Plot.app q21 (hy q17)) q22) q23 :); (Plot.app q24 q19 :)
        have q26 := @legal_fun (NSA.Obj.El hPrimes) (fun x => Scale.R G) (internalSpace Dyn) q10 (instLawElInternalSpaceDyn hPrimes) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => gainAt b ⊤ i) q25
        have q27 := @Tally.Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El hPrimes) (Scale.sumOn t.pays) (Tally.instSummatorRElReval (HMeasure.count t.pays)) (fun i => gainAt b ⊤ i) q26
        have q37 := fun (q28 : Probe) (q29 : NSA.Obj.El q28.obj → NSA.Obj.El hPrimes) (q30 : Plot q29) => have q31 := (@legal_auto _ _ _ (@Obj.instAllLegal G κC C) X q28 :); have q32 := (Plot.app (@legal_wear G κC C κH H t
          (modified W) q28) q31 :); have q33 := (@legal_auto _ _ _ (@allLegal G κC C κH H t (modified W) X X') (label a) q28 :); have q34 := (Plot.app (Plot.app (Plot.app q32 (this q28)) (hy q28)) q33 :); have q35 := (@legal_auto _ _ _
          (@Sub.instAllLegal G κC C X) ⊤ q28 :); (Plot.app (Plot.app (Plot.app q34 (hi q28)) q35) q30 :)
        have q38 := @legal_fun (NSA.Obj.El hPrimes) (fun x => Scale.R G) (internalSpace Dyn) q10 (instLawElInternalSpaceDyn hPrimes) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => wear (label a) i ⊤ i_1) q37
        have q39 := @Tally.Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El hPrimes) (Scale.sumOn t.pays) (Tally.instSummatorRElReval (HMeasure.count t.pays)) (fun i_1 => wear (label a) i ⊤ i_1) q38
        have q40 := @Tally.instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q14 q15 _ (@Tally.instSupportCount hPrimes t.pays)
        have q41 := @Scale.instIsStrictOrderedRingR G
        exact @Tally.Sums.along _ _ _ _ _ Eq false (Tally.Attains.instAscendEq (Scale.sumOn t.pays) false) _ _ _ _ (Tally.Sums.sub _ q16 q27) q39 True.intro q0))
    intro p hp
    rw [wear,red_label,(h p (t.only hp)).leak_range (a.valid (t.only hp)) (v (t.only hp))]
    simp [gainAt,b,recut]
  simp only [mark_label]
  have eq : b.root.mark ⊤ = a.root.mark ⊤ := rfl
  simp only [eq]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _ _ _
   let q2 := Scale.R.val (mark a.root ⊤ + gain a ⊤)
   let q3 := Scale.R.val (mark a.root ⊤ + gain b ⊤) + Scale.R.val (fee (label a) i ⊤)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := q2 - q3
   let q7 := max q6 0
   let q8 := Tropic.Op.sub q5 q7 (Tropic.Step.zero q5)
   let q9 : (Tropic.Basis q5) := { base := 29, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Scale.R.val (mark a.root ⊤)) (Tropic.fork q5 1 (fun h => Scale.R.val (gain a ⊤)) fun h => Scale.R.val
                                     (mark a.root ⊤) + Scale.R.val (gain a ⊤))) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => Scale.R.val (gain b ⊤)) fun h => Scale.R.val (mark a.root ⊤) + Scale.R.val (gain b ⊤)) (Tropic.fork q5 5 (fun h =>
                                     Scale.R.val (fee (label a) i ⊤)) fun h => q3))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q6) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 q7 q6) fun h => q7)) (Tropic.fork q5 11 (Tropic.fork q5 10
     (fun h => q8) fun h => Tropic.Step.zero q5) (Tropic.fork q5 12 (fun h => Scale.R.val (gain a ⊤) - Scale.R.val (gain b ⊤)) fun h => Tropic.Op.sub q5 (Scale.R.val (gain a ⊤) - Scale.R.val (gain b ⊤)) (Scale.R.val (fee
     (label a) i ⊤))))) }
   have q10 := Tropic.spot_intro q5 q9 0 (Scale.R.val (mark a.root ⊤)) 29 rfl rfl
   have q11 := Tropic.spot_intro q5 q9 1 (Scale.R.val (gain a ⊤)) 29 rfl rfl
   have q12 := Tropic.spot_intro q5 q9 2 (Scale.R.val (mark a.root ⊤) + Scale.R.val (gain a ⊤)) 29 rfl rfl
   have q13 := @Eq.refl (Hy ℝ) (Scale.R.val (mark a.root ⊤) + Scale.R.val (gain a ⊤))
   have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q9 _ _ q10 _ _ (@Tropic.spot_intro q5 q9 3 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 4 _ 29 rfl rfl) rfl)
   have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 q13) _ q14
   have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 4 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 5 _ 29 rfl rfl) q3 _ (@Tropic.spot_intro q5 q9 6 q3 29 rfl rfl) rfl)) _
     (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 q6 _ (@Tropic.spot_intro q5 q9 7 q6 29 rfl rfl) q3 _ (@Tropic.spot_intro q5 q9 6 q3 29 rfl rfl) _ _ q12 (@Tropic.Op.subRow q5 _ q3)))
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 8 _ 29 rfl rfl) q6 _ (@Tropic.spot_intro q5 q9 7 q6 29 rfl rfl) q7 _ (@Tropic.spot_intro q5 q9 9 q7 29 rfl rfl) (@Tropic.Op.subRow q5 q7 q6)) _
     (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 q8 _ (@Tropic.spot_intro q5 q9 10 q8 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 11 _ 29 rfl rfl) q7 _ (@Tropic.spot_intro q5 q9 9 q7 29 rfl rfl) (@Tropic.Op.subRow q5 q7 _)))
   have q18 := Tropic.Lin.rzPlus _ _ _ q17 _ (@Tropic.Lin.rzPlus q5 q9 _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 12 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 3 _ 29 rfl rfl) _ _ q11 (@Tropic.Op.subRow q5 _ _)) _
     (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 13 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 5 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 12 _ 29 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16) _ q18
   have q20 := Tropic.spot_intro q5 q9 11 (Tropic.Step.zero q5) 29 rfl rfl
   have q21 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
   have q22 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q19) (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q20 q21)
   have q25 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 q8 _ (@Tropic.spot_intro q5 q9 10 q8 29 rfl rfl) _ _ q20 q7 _ (Tropic.spot_intro q5 q9 9 q7 29 rfl rfl) (@Tropic.Op.subRow q5 q7 _)))
   let q29 := Tropic.Step.one q5
   have q33 := fun (q31 : Tropic.Good q5 false false q29) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q31)
   have q42 := @Iff.mp (Scale.R.val (gain a ⊤ - gain b ⊤) = Scale.R.val (fee (label a) i ⊤)) (Tropic.Good q5 false false (Tropic.Op.sub q5 (Scale.R.val (gain a ⊤) - Scale.R.val (gain b ⊤)) (Scale.R.val (fee (label a) i ⊤))))
     (@Tropic.Op.eqSub q5 _ _) (@Iff.mp _ _ (@RTrop.eq G _ _) e)
   have q43 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q5 q9 13 _ 29 rfl rfl) (Tropic.Step.of_zero _ _ true q42)
   have q50 := fun (q1 : ¬AlmostLE (Scale.v t.r) q2 q3) => have q30 := (fun (q28 : ¬Tropic.Cmp q5 (Scale.v t.r) q29 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q28) :); have q34 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q30) q33 :); have q36 := (fun (q24 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q7 q8) => have q26 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q9 10 q8 29 rfl rfl) q24 :);
     have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Lin.ofGood _ _ false q7 false _ _ q20 rfl) (Tropic.Pack.spot (Nat.pow 29 10)) q26 :); (Tropic.Lin.finish q5 q9 false q7 false (Tropic.Pack.spot
     (Nat.pow 29 9)) (Tropic.spot_intro q5 q9 9 q7 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q27) 0 (@Tropic.checked q5 q9 _ 29 rfl rfl) q34 :) :); have q39 := (fun
     (q23 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q7 q6)) => have q37 := (Tropic.Op.maxComp q5 q6 (Tropic.Step.zero q5) q23 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q34 q37 :) :);
     have q40 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q39) :); have q41 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q5 q9 8 _ 29 rfl rfl) q40 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 8))) q41 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) q43 :); have q48 := (fun (q45 : Tropic.Good q5 true true q8) => have q46 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q5 q6
     (Tropic.Step.zero q5)) q45 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q34 q46 :) :);
     (Tropic.Lin.finish q5 q9 true q8 true (Tropic.Pack.spot (Nat.pow 29 10)) (@Tropic.spot_intro _ _ 10 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
        (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 5)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 29 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot
        (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))))))) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 29 13))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q44) 0 (@Tropic.checked q5 q9 _ 29 rfl rfl) q48 :)
   exact Classical.byContradiction q50)

end Cover
end Curve
end OAI.NumberTheory.RankCircuits.Square
