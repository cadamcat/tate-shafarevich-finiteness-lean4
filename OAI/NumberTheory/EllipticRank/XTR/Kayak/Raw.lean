-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Focus

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current

/-- Accuracy relative to a squared budget. -/
def mist (r : G.R) := r / G.res Current.base ^ 37

/-- Cube on masks, with estimates on deck (expected pair costs,
singleton signal and growth, small rectangle and recoding errors).
Before localization: price scale r could still be very small. -/
structure Raw (f : File) (Z : Cube V) (r : G.R) : Prop where
  mass : ledgerD.Mod V.dim.val
  big : 1 ≤ V.dim
  pos : 0 < r
  pays : ¬ ledgerD.Tiny r.val
  legal : Legal Z
  unit : ∀ S x, (Z S x).Within 0 1
  reads : ∀ S x x', (∀ r i, i ∈ S → x r i = x' r i) → Z S x = Z S x'
  signal : ∀ i ∈ deck, r/1000000 ≤ d2 (Z {i}) (Z ∅) / V.dim
  growth : ∀ S, S ⊆ deck → d2 (Z S) (Z ∅) / V.dim ≤
    2^100 * r * (cap G S + 1)
  gate : ∀ S, S ⊆ deck → ∀ c, Focus (f c) S →
    cost (Z S) (align (f c)) / V.dim ≤ mist r
  perm : ∀ S, S ⊆ deck → ∀ p, Local p deck →
    d2 (Z S) (fun x => Z (himage p S) (ren p x)) / V.dim ≤ mist r
  rect : ∀ a b c d, a ⊆ deck → b ⊆ deck → c ⊆ deck → d ⊆ deck →
    Rect a b c d → gap (Z a) (Z b) (Z c) (Z d) / V.dim ≤ mist r


namespace Good
variable {f : File} {X : Vertex → V.Flag} {r : G.R} {Y : Run V}
variable (h : Good f X r Y)
include h

variable {W : C.Obj} {Z : Cube W} (p : Print Y r W Z)

include p

def readPair (Y : Run V) (S T) :=
  ravg (fun i => ravg fun w => ravg fun b =>
    d2 (shortRead Y S i w b) (shortRead Y T i w b))

omit h in
theorem print_pair (S T) :
    |d2 (Z S) (Z T) / W.dim - readPair Y S T| ≤ dust r := by
  have a z : act (1 : HPerm Vertex) z = z := by (suffices q0 : ∀ (capture capture_1 capture_2 : ℕ) (z : (Fin capture × Fin capture_1 → Fin capture_2 → Bool) × (Fin capture × Fin capture_1 → Fin capture_2 → Bool)), DFunLike.coe
                                                   (Equiv.prodCongr (Equiv.refl (Fin capture × Fin capture_1 → Fin capture_2 → Bool)) (Equiv.refl (Fin capture × Fin capture_1 → Fin capture_2 → Bool))) z = z from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    let q8 := GermKit.U.standard Type
                                                    have q65 := fun (q1 : ShelfModel.Stage) => have q63 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 chunks q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                      (fixed ℕ) _ chunks _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      Type) q8 _ Current.Piece _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q10 :); have q61 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 height q4) =>
                                                      have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                      Fin ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Depth _ (fun i => Fin (q4 i)) q11 q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                      ρ.1.2 × ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Row _ (fun i => Fin (q2 i) × Fin (q4 i)) (@Transfer.Prog.models_empty q1) q15 :); have q59 := (fun
                                                      (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 cols q6) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q6 (@Transfer.Prog.models_empty q1) q7 :);
                                                      have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q6 i))
                                                      (@Transfer.Prog.models_empty q1) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q19 (@Transfer.tr_std q1 Type Bool) :);
                                                      have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Packet Col) _ (fun i => Fin
                                                      (q6 i) → Bool) q16 q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Vertex _ (fun i =>
                                                      Fin (q2 i) × Fin (q4 i) → Fin (q6 i) → Bool) (@Transfer.Prog.models_empty q1) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Vertex _ (fun i => Fin (q2 i) × Fin
                                                      (q4 i) → Fin (q6 i) → Bool) q24 q23 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q25 :); have q58 := (fun (q27 : Reidx q1)
                                                      (q28 : (i : ShelfModel.Sample) → (Fin (q2 (q27.run i)) × Fin (q4 (q27.run i)) → Fin (q6 (q27.run i)) → Bool) × (Fin (q2 (q27.run i)) × Fin (q4 (q27.run i)) → Fin (q6
                                                      (q27.run i)) → Bool)) (q29 : Rep q27.stage z q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Current.Piece _ (fun i => Fin (q2 (q27.run i)))
                                                      (@Transfer.Prog.models_empty q27.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q27.stage)
                                                      (@Rep.reidx q1 _ _ _ q2 q3 q27))) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Depth _ (fun i => Fin (q4 (q27.run i))) q30 (@Transfer.Prog.rep_readType _ _ _ _ _
                                                      (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx q1 _ _ _ q4 q5 q27))) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                      ρ.1.2 × ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Row _ (fun i => Fin (q2 (q27.run i)) × Fin (q4 (q27.run i)))
                                                      (@Transfer.Prog.models_empty q27.stage) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Col _ (fun i => Fin (q6 (q27.run i)))
                                                      (@Transfer.Prog.models_empty q27.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q27.stage)
                                                      (@Rep.reidx q1 _ _ _ q6 q7 q27))) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q34 (@Transfer.tr_std q27.stage Type Bool) :);
                                                      have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Packet Col) _ (fun i => Fin (q6
                                                      (q27.run i)) → Bool) q33 q36 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Vertex _
                                                      (fun i => Fin (q2 (q27.run i)) × Fin (q4 (q27.run i)) → Fin (q6 (q27.run i)) → Bool) (@Transfer.Prog.models_empty q27.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      Type) q8 _ Vertex _ (fun i => Fin (q2 (q27.run i)) × Fin (q4 (q27.run i)) → Fin (q6 (q27.run i)) → Bool) q39 q38 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                      ρ.1.2 × ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ World _ (fun i => (Fin (q2 (q27.run i)) × Fin (q4 (q27.run i)) → Fin (q6
                                                      (q27.run i)) → Bool) × (Fin (q2 (q27.run i)) × Fin (q4 (q27.run i)) → Fin (q6 (q27.run i)) → Bool)) (@Transfer.Prog.models_empty q27.stage) q41 :);
                                                      have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ World _ (fun i => (Fin (q2 (q27.run i)) × Fin (q4 (q27.run i)) → Fin (q6 (q27.run i)) → Bool) × (Fin (q2 (q27.run i)) × Fin
                                                      (q4 (q27.run i)) → Fin (q6 (q27.run i)) → Bool)) q42 q41 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => q2 (q27.run i))
                                                      (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q3 q27) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q4 (q27.run i)) q44
                                                      (Rep.reidx q5 q27) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q6 (q27.run i)) q45 (Rep.reidx q7 q27) :);
                                                      have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@instOneElHPerm._proof_1 Vertex) _ q39 :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      (Fin ρ.1.1.2 × Fin ρ.1.2 → Fin ρ.2 → Bool) ≃ (Fin ρ.1.1.2 × Fin ρ.1.2 → Fin ρ.2 → Bool)) (HPerm Vertex) _ 1 _ (fun i => Equiv.refl (Fin (q2 (q27.run i)) × Fin (q4 (q27.run i)) → Fin (q6
                                                      (q27.run i)) → Bool)) q46 q47 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (act._proof_1 1) _ q48 :); have q50 := (@Transfer.Prog.models_push q27.stage
                                                      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv World World) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                      Type) q8 Transfer.Prog.empty World) World) (act 1) (fun i => ⟨⟨PUnit.unit, (Fin (q2 (q27.run i)) × Fin (q4 (q27.run i)) → Fin (q6 (q27.run i)) → Bool) × (Fin (q2 (q27.run i)) × Fin (q4
                                                      (q27.run i)) → Fin (q6 (q27.run i)) → Bool)⟩, (Fin (q2 (q27.run i)) × Fin (q4 (q27.run i)) → Fin (q6 (q27.run i)) → Bool) × (Fin (q2 (q27.run i)) × Fin (q4 (q27.run i)) → Fin (q6
                                                      (q27.run i)) → Bool)⟩) (fun i => Equiv.prodCongr (Equiv.refl (Fin (q2 (q27.run i)) × Fin (q4 (q27.run i)) → Fin (q6 (q27.run i)) → Bool)) (Equiv.refl (Fin (q2 (q27.run i)) × Fin (q4
                                                      (q27.run i)) → Fin (q6 (q27.run i)) → Bool))) q43 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) World _ z _ q28 q50 q29 :);
                                                      have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 World World (act 1) z) _ q51 :); have q53 := (Transfer.tr_eq _ _ (HEquiv.eval (act 1) z) _ _ _ q52 q29 :);
                                                      have q56 := (fun (q54 : ShelfModel.Sample) => q0 (q2 (q27.run q54)) (q4 (q27.run q54)) (q6 (q27.run q54)) (q28 q54) :); (Transfer.doneBase q27.stage _
                                                      (Transfer.finish _ _ q53 q56) :) :); (Transfer.discharge _ _ World _ _ q26 q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q59 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q63 :)
                                                    exact Transfer.doneClose _ _ q65); clear z; intro capture capture capture z); rfl
  simpa [a,readPair] using p.pair S T 1 (by intro; simp [a])

set_option maxHeartbeats 4000000 in
theorem print_signal (i : Col) (m : i ∈ deck) :
    r/1000000 ≤ d2 (Z {i}) (Z ∅) / W.dim := by
  have ly : Legal Y := h.legal
  have v : r/100000 ≤ readPair Y {i} ∅ := by
    unfold readPair
    (suffices q0 : ∀ (x16 : NSA.Obj.El Time), @LE.le (Scale.R G) _ (r / 100000) (@ravg G Stream readPair._proof_1 readPair._proof_2 (fun (w : NSA.Obj.El Stream) => @ravg G Flip readPair._proof_3 readPair._proof_4 (fun
       (b : NSA.Obj.El Flip) => @d2 G κ C V World readPair._proof_5 readPair._proof_6 (shortRead Y {i} x16 w b) (shortRead Y ∅ x16 w b)))) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @instTestableOfAir _ (@instAirOfSmallRoot _ instSmallRootTime)
        have q2 := instHFiniteHFin rounds
        have q3 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif Time)) q1
        have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99998)
        have q5 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q3) (r / 100000) rfl
        have q11 := @instAirProdObj _ _ (@instAirOfSmallRoot _ instSmallRootSize) (@instAirOfSmallRoot _ instSmallRootSize)
        have q12 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ instSmallRootTime q11)
        have q16 := @instHFiniteProdObj _ _ (instHFiniteHFin (short + 1)) (instHFiniteHFin (short + 1))
        have q20 := @instNonemptyElProdObj _ _ instNonemptyElSize instNonemptyElSize
        have q29 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
        have q30 := @instAirArrOfSmallRoot _ _ instSmallRootTime (@instAirOfSmallRoot _ q29)
        have q34 := @instHFiniteArr _ _ q2 (@instHFiniteFixedOfFinite _ Bool.instFinite)
        have q48 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
        have q49 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q29)
        have q50 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q48 q49)
        have q54 := @instNonemptyElProdObj _ _ (@tape_nonempty Col Row) (@tape_nonempty Col Row)
        let q68 : (Space.{1}) := Space.witness (internalSpace Dyn)
        have q69 := @testable_prod _ _ q50 q50
        have q72 := @packet_nonempty (HFin rounds)
        have q74 := fun (q6 : Probe) (q7 : NSA.Obj.El q6.obj → NSA.Obj.El Time) (q8 : Plot q7) => have q9 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Stream q6 :); have q13 := (plot_proof (fun
          (q10 : NSA.Obj.El q6.obj) => q12) :); have q14 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q6) q9) (fun (q10 : NSA.Obj.El q6.obj) => q12) q13 :); have q17 := (fun (q15 : NSA.Obj.El q6.obj) =>
          @instHFiniteArr _ _ q2 q16 :); have q18 := (@Plot.app _ _ _ _ _ _ _ _ q14 q17 (plot_proof q17) :); have q21 := (fun (q19 : NSA.Obj.El q6.obj) => @instNonemptyElArr (HFin rounds) _ q20 :);
          have q22 := (@Plot.app _ _ _ _ _ _ _ _ q18 q21 (plot_proof q21) :); have q71 := (fun (q23 : Probe) (q24 : NSA.Obj.El (Arr q23.obj q6.obj)) (q25 : NSA.Obj.El q23.obj → NSA.Obj.El Stream) (q26 : Plot q25) =>
          have q27 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip q23 :); have q31 := (fun (q28 : NSA.Obj.El q23.obj) => @instTestableOfAir _ q30 :); have q32 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
          (@legal_ravg.{0} G q23) q27) q31 (plot_proof q31) :); have q35 := (plot_proof (fun (q33 : NSA.Obj.El q23.obj) => q34) :); have q36 := (@Plot.app _ _ _ _ _ _ _ _ q32 (fun (q33 : NSA.Obj.El q23.obj) => q34) q35 :); have q38 := (fun
          (q37 : NSA.Obj.El q23.obj) => @packet_nonempty (HFin rounds) :); have q39 := (@Plot.app _ _ _ _ _ _ _ _ q36 q38 (plot_proof q38) :); have q67 := (fun (q40 : Probe) (q41 : NSA.Obj.El (Arr q40.obj q23.obj))
          (q42 : NSA.Obj.El q40.obj → NSA.Obj.El Flip) (q43 : Plot q42) => have q44 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q40 :); have q45 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) World q40 :);
          have q46 := (Plot.app (Plot.app (@legal_d2 G κ C q40) q44) q45 :); have q51 := (fun (q47 : NSA.Obj.El q40.obj) => @testable_prod _ _ q50 q50 :); have q52 := (@Plot.app _ _ _ _ _ _ _ _ q46 q51 (plot_proof q51) :);
          have q55 := (plot_proof (fun (q53 : NSA.Obj.El q40.obj) => q54) :); have q56 := (@Plot.app _ _ _ _ _ _ _ _ q52 (fun (q53 : NSA.Obj.El q40.obj) => q54) q55 :); have q57 := (Plot.app (Plot.app (@legal_shortRead G κ C q40) q44)
          (ly q40) :); have q58 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) ({i}) q40 :); have q59 := (Plot.app (@legal_ieval_const q40.obj q23.obj q41 q40) (plot_id q40) :); have q60 := (Plot.app
          (@legal_ieval_const q23.obj q6.obj q24 q40) q59 :); have q61 := (Plot.app (Plot.app q57 q58) (Plot.app (Plot.asLegal q8 q40) q60) :); have q62 := (Plot.app q61 (Plot.app (Plot.asLegal q26 q40) q59) :);
          have q63 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) ∅ q40 :); have q64 := (Plot.app (Plot.app q57 q63) (Plot.app (Plot.asLegal q8 q40) q60) :); have q65 := (Plot.app q64 (Plot.app (Plot.asLegal q26 q40) q59) :); (Plot.app
          (Plot.app q56 (Plot.app q62 q43)) (Plot.app q65 q43) :) :); have q70 := (@plot_fun q23 (fun i => NSA.Obj.El Flip) (fun i x => Scale.R G) (internalSpace Dyn) q68 (fun i => instLawElInternalSpaceDyn Flip) (fun i x =>
          Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 b => d2 (shortRead Y {i} (q7 (ieval q24 i_1)) (q25 i_1) b) (shortRead Y ∅ (q7 (ieval q24 i_1)) (q25 i_1) b)) q67 :); (Plot.app q39 q70 :) :); have q73 := (@plot_fun q6 (fun i =>
          NSA.Obj.El Stream) (fun i x => Scale.R G) (internalSpace Dyn) q68 (fun i => instLawElInternalSpaceDyn Stream) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 w => ravg fun b => d2 (shortRead Y {i} (q7 i_1) w b)
          (shortRead Y ∅ (q7 i_1) w b)) q71 :); (Plot.app q22 q73 :)
        have q75 := @instHFiniteArr _ _ q2 q16
        have q76 := @instNonemptyElArr (HFin rounds) _ q20
        have q77 := @legal_fun (NSA.Obj.El Time) (fun x => Scale.R G) (internalSpace Dyn) q68 (instLawElInternalSpaceDyn Time) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun w => ravg fun b => d2
          (shortRead Y {i} i_1 w b) (shortRead Y ∅ i_1 w b)) q74
        have q78 := @instModMassMeasure Time G (HDist.unif Time)
        have q79 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Time) ravg (instSummatorRElReval (HDist.measure (HDist.unif Time))) (fun i_1 => ravg fun w => ravg fun b => d2 (shortRead Y {i} i_1 w b) (shortRead Y ∅ i_1 w b)) q77
        have q80 := @instSupportSupp Time (HDist.measure (HDist.unif Time))
        have q81 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q3 q78 _ q80
        have q82 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q5 q79 True.intro q0)); intro t; 
                        (suffices q0 : ∀ (x17 : NSA.Obj.El Stream), @LE.le (Scale.R G) _ (r / 100000) (@ravg G Flip readPair._proof_3 readPair._proof_4 (fun (b : NSA.Obj.El Flip) => @d2 G κ C V World readPair._proof_5 readPair._proof_6
                           (shortRead Y {i} t x17 b) (shortRead Y ∅ t x17 b))) from (by
                            set_option backward.isDefEq.respectTransparency false in
                            have q1 := @instAirProdObj _ _ (@instAirOfSmallRoot _ instSmallRootSize) (@instAirOfSmallRoot _ instSmallRootSize)
                            have q2 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ instSmallRootTime q1)
                            have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin (short + 1)) (instHFiniteHFin (short + 1))
                            have q4 := @instHFiniteArr _ _ (instHFiniteHFin rounds) q3
                            have q5 := @instNonemptyElProdObj _ _ instNonemptyElSize instNonemptyElSize
                            have q6 := @instNonemptyElArr (HFin rounds) _ q5
                            have q7 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif Stream)) q2
                            have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99998)
                            have q9 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q7) (r / 100000) rfl
                            have q15 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                            have q16 := @instAirArrOfSmallRoot _ _ instSmallRootTime (@instAirOfSmallRoot _ q15)
                            have q20 := @instHFiniteArr _ _ (instHFiniteHFin rounds) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                            have q34 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                            have q35 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q15)
                            have q36 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q34 q35)
                            have q40 := @instNonemptyElProdObj _ _ (@tape_nonempty Col Row) (@tape_nonempty Col Row)
                            have q52 := @testable_prod _ _ q36 q36
                            have q54 := fun (q10 : Probe) (q11 : NSA.Obj.El q10.obj → NSA.Obj.El Stream) (q12 : Plot q11) => have q13 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip q10 :); have q17 := (fun
                              (q14 : NSA.Obj.El q10.obj) => @instTestableOfAir _ q16 :); have q18 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q10) q13) q17 (plot_proof q17) :); have q21 := (plot_proof (fun
                              (q19 : NSA.Obj.El q10.obj) => q20) :); have q22 := (@Plot.app _ _ _ _ _ _ _ _ q18 (fun (q19 : NSA.Obj.El q10.obj) => q20) q21 :); have q24 := (fun (q23 : NSA.Obj.El q10.obj) => @packet_nonempty
                              (HFin rounds) :); have q25 := (@Plot.app _ _ _ _ _ _ _ _ q22 q24 (plot_proof q24) :); have q51 := (fun (q26 : Probe) (q27 : NSA.Obj.El (Arr q26.obj q10.obj)) (q28 : NSA.Obj.El q26.obj → NSA.Obj.El Flip)
                              (q29 : Plot q28) => have q30 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q26 :); have q31 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) World q26 :); have q32 := (Plot.app (Plot.app
                              (@legal_d2 G κ C q26) q30) q31 :); have q37 := (fun (q33 : NSA.Obj.El q26.obj) => @testable_prod _ _ q36 q36 :); have q38 := (@Plot.app _ _ _ _ _ _ _ _ q32 q37 (plot_proof q37) :); have q41 := (plot_proof (fun
                              (q39 : NSA.Obj.El q26.obj) => q40) :); have q42 := (@Plot.app _ _ _ _ _ _ _ _ q38 (fun (q39 : NSA.Obj.El q26.obj) => q40) q41 :); have q43 := (Plot.app (Plot.app (@legal_shortRead G κ C q26) q30) (ly q26) :);
                              have q44 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) ({i}) q26 :); have q45 := (@legal_auto _ _ _ (NSA.instAllLegalEl Time) t q26 :); have q46 := (Plot.app (@legal_ieval_const q26.obj q10.obj q27 q26)
                              (plot_id q26) :); have q47 := (Plot.app (Plot.app (Plot.app q43 q44) q45) (Plot.app (Plot.asLegal q12 q26) q46) :); have q48 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) ∅ q26 :); have q49 := (Plot.app
                              (Plot.app (Plot.app q43 q48) q45) (Plot.app (Plot.asLegal q12 q26) q46) :); (Plot.app (Plot.app q42 (Plot.app q47 q29)) (Plot.app q49 q29) :) :); have q53 := (@plot_fun q10 (fun i => NSA.Obj.El Flip)
                              (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn Flip) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 b => d2 (shortRead Y {i} t
                              (q11 i_1) b) (shortRead Y ∅ t (q11 i_1) b)) q51 :); (Plot.app q25 q53 :)
                            have q55 := @packet_nonempty (HFin rounds)
                            have q56 := @legal_fun (NSA.Obj.El Stream) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Stream) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                              (fun i_1 => ravg fun b => d2 (shortRead Y {i} t i_1 b) (shortRead Y ∅ t i_1 b)) q54
                            have q57 := @instModMassMeasure Stream G (HDist.unif Stream)
                            have q58 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Stream) ravg (instSummatorRElReval (HDist.measure (HDist.unif Stream))) (fun i_1 => ravg fun b => d2 (shortRead Y {i} t i_1 b)
                              (shortRead Y ∅ t i_1 b)) q56
                            have q59 := @instSupportSupp Stream (HDist.measure (HDist.unif Stream))
                            have q60 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q7 q57 _ q59
                            have q61 := @Scale.instIsStrictOrderedRingR G
                            exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q9 q58 True.intro q0)); intro w; 
                                            (suffices q0 : ∀ (x18 : NSA.Obj.El Flip), @LE.le (Scale.R G) _ (r / 100000) (@d2 G κ C V World readPair._proof_5 readPair._proof_6 (shortRead Y {i} t w x18) (shortRead Y ∅ t w x18)) from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                have q1 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                                                have q2 := @instAirArrOfSmallRoot _ _ instSmallRootTime (@instAirOfSmallRoot _ q1)
                                                have q3 := @instHFiniteArr _ _ (instHFiniteHFin rounds) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                                have q4 := @packet_nonempty (HFin rounds)
                                                have q5 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif Flip)) (@instTestableOfAir _ q2)
                                                have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99998)
                                                have q7 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q5) (r / 100000) rfl
                                                have q14 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                                                have q15 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q1)
                                                have q16 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q14 q15)
                                                have q20 := @instNonemptyElProdObj _ _ (@tape_nonempty Col Row) (@tape_nonempty Col Row)
                                                have q30 := fun (q8 : Probe) (q9 : NSA.Obj.El q8.obj → NSA.Obj.El Flip) (q10 : Plot q9) => have q11 := (Plot.app (@legal_d2 G κ C q8) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q8) :);
                                                  have q12 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) World q8 :); have q17 := (fun (q13 : NSA.Obj.El q8.obj) => @testable_prod _ _ q16 q16 :);
                                                  have q18 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q11 q12) q17 (plot_proof q17) :); have q21 := (plot_proof (fun (q19 : NSA.Obj.El q8.obj) => q20) :);
                                                  have q22 := (@Plot.app _ _ _ _ _ _ _ _ q18 (fun (q19 : NSA.Obj.El q8.obj) => q20) q21 :); have q23 := (Plot.app (@legal_shortRead G κ C q8) (@legal_auto _ _ _
                                                  (@Obj.instAllLegal G κ C) V q8) :); have q24 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) ({i}) q8 :); have q25 := (Plot.app (Plot.app (Plot.app q23 (ly q8)) q24) (@legal_auto _ _ _
                                                  (NSA.instAllLegalEl Time) t q8) :); have q26 := (@legal_auto _ _ _ (NSA.instAllLegalEl Stream) w q8 :); have q27 := (Plot.app (Plot.app q23 (ly q8)) (@legal_auto _ _ _
                                                  (NSA.instAllLegalEl Mask) ∅ q8) :); have q28 := (Plot.app q27 (@legal_auto _ _ _ (NSA.instAllLegalEl Time) t q8) :); (Plot.app (Plot.app q22 (Plot.app (Plot.app q25 q26) q10)) (Plot.app
                                                  (Plot.app q28 q26) q10) :)
                                                have q31 := @testable_prod _ _ q16 q16
                                                have q32 := @legal_fun (NSA.Obj.El Flip) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Flip) (fun x =>
                                                  Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => d2 (shortRead Y {i} t w i_1) (shortRead Y ∅ t w i_1)) q30
                                                have q33 := @instModMassMeasure Flip G (HDist.unif Flip)
                                                have q34 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Flip) ravg (instSummatorRElReval (HDist.measure (HDist.unif Flip))) (fun i_1 => d2 (shortRead Y {i} t w i_1)
                                                  (shortRead Y ∅ t w i_1)) q32
                                                have q35 := @instSupportSupp Flip (HDist.measure (HDist.unif Flip))
                                                have q36 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q5 q33 _ q35
                                                have q37 := @Scale.instIsStrictOrderedRingR G
                                                exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q7 q34 True.intro q0)); intro b
    apply h.signal (by (suffices q0 : ∀ (capture : ℕ) (t : Fin capture), t.val ≤ capture from (by
                           set_option backward.isDefEq.respectTransparency false in
                           have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 rounds q2) => have q16 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i)))
                             (q6 : Rep q4.stage t q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rounds _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                             have q8 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin rounds) _ t _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 rounds t) _ q8 :);
                             have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval t) _ (fun i => (q5 i).val) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                             (fixed ℕ) _ rounds _ (fun i => q2 (q4.run i)) q10 (Rep.reidx q3 q4) :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q14 := (fun (q13 : ShelfModel.Sample) => q0 (q2
                             (q4.run q13)) (q5 q13) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q12 q14) :) :); (Transfer.discharge _ _ Time _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                             (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
                           exact Transfer.doneClose _ _ q20); clear t; intro capture t); omega) w _ i m
    · simp
    · rw [HFinset.mem_union]; rintro (a|a)
      · (suffices q0 : ∀ (capture : ℕ) (i : Fin capture), Membership.mem (γ := Finset (Fin capture)) ∅ i → False from (by
            set_option backward.isDefEq.respectTransparency false in
            have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 cols q2) => have q18 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i))) (q6 : Rep q4.stage i q5) =>
              have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
              (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ _ q2 q3 q4))) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
              (@HFinset.instEmptyCollectionEl._proof_1 Col) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset Col) _ ∅ _ (fun i => ∅) q7 q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ =>
              ρ.1.2) Col _ i _ q5 q9 q6 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q10 :); have q17 := (fun (q12 : Reidx q4.stage) (q13 : ∀ (i : ShelfModel.Sample), Membership.mem (γ := Finset (Fin (q2 (q4.run
              (q12.run i))))) ∅ (q5 (q12.run i))) => have q15 := (fun (q14 : ShelfModel.Sample) => q0 _ _ (q13 q14) :); have q16 := (Transfer.finish _ _ (@Transfer.tr_const q12.stage False) q15 :); (Transfer.doneBase q12.stage _ q16 :) :);
              (Transfer.dischargeProof _ _ _ a _ q11 q17 :) :); (Transfer.discharge _ _ Col _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q18 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :)
            exact Transfer.doneClose _ _ q22); clear i m a; intro capture i a); simp at a
      exact (clear_road (by (suffices q0 : ∀ (capture : ℕ) (t : Fin capture), t.val + 1 ≤ capture from (by
                                set_option backward.isDefEq.respectTransparency false in
                                have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 rounds q2) => have q19 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i)))
                                  (q6 : Rep q4.stage t q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rounds _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                  have q8 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin rounds) _ t _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 rounds t) _ q8 :);
                                  have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval t) _ (fun i => (q5 i).val) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                  (fixed ℕ) _ 1 _ (fun i => 1) q10 (@Transfer.tr_std q4.stage ℕ 1) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval t) 1) _ q11 :);
                                  have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval t + 1) _ (fun i => (q5 i).val + 1) (@Transfer.Prog.models_empty q4.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                                  ℕ) (fixed ℕ) _ rounds _ (fun i => q2 (q4.run i)) q13 (Rep.reidx q3 q4) :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q17 := (fun (q16 : ShelfModel.Sample) => q0 (q2
                                  (q4.run q16)) (q5 q16) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q15 q17) :) :); (Transfer.discharge _ _ Time _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                  (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :)
                                exact Transfer.doneClose _ _ q23); clear t a; intro capture t); omega) a).1 m
    · exact fun _ k => HFinset.mem_union.mpr (.inr (bulk_road k))
  have e := print_pair p {i} ∅
  unfold dust at e
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
   have q3 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
   have q4 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
   have q5 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q4)
   have q6 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q3 q5)
   have q7 := @tape_nonempty Col Row
   let q8 := d2 (Z {i}) (Z ∅)
   let q9 : (Hy ℝ) := hnatCast cols
   have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
   let q13 := Tropic.Step.one q12
   let q15 := Slack 700000000
   let q16 := Tropic.Step.zero q12
   have q18 := fun (q14 : Tropic.Good q12 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q12 true true q15) (Tropic.Op.ltNot q12 q16 q15) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q12 q15 true q14)
   have q19 := Tropic.Step.cmp_link q12 (Scale.v root) q15 q13 (@And.right _ _ (@SlackS_cmp _)) q18
   let q20 := Scale.R.val (Scale.res G q9)
   let q21 := q9 - q20
   let q22 := Tropic.Step.cost q12 (hnatCast Current.base)
   let q23 : (Hy ℝ) := hnatCast Current.base ^ 100
   let q24 := Tropic.Step.cost q12 (Scale.v root)
   let q25 := Tropic.Op.inv q12 1000000
   have q26 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q27 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val r) (@Scale.R.val G 1000000)
   let q28 := Scale.R.val q8 / Scale.R.val (dim W)
   let q29 := Tropic.Op.sub q12 q27 q28
   let q30 := Scale.R.val r / Scale.R.val (Scale.res G q9 ^ 8)
   have q31 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99998)
   let q32 := q20 ^ 8
   let q33 := @Tropic.Basis.mk q12 (nat_lit 8000003) (@Tropic.fork q12 (nat_lit 15) (Tropic.fork q12 7 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q21) fun h => q13) (Tropic.fork q12 2 (fun h => q22) fun h =>
     hnatCast Current.base)) (Tropic.fork q12 5 (Tropic.fork q12 4 (fun h => q23) fun h => Tropic.Op.sub q12 q9 q23) (Tropic.fork q12 6 (fun h => q9) fun h => Tropic.Op.sub q12 (hnatCast Current.base) q15))) (Tropic.fork q12 11
     (Tropic.fork q12 9 (Tropic.fork q12 8 (fun h => q15) fun h => q24) (Tropic.fork q12 10 (fun h => Scale.v root) fun h => q25)) (Tropic.fork q12 13 (Tropic.fork q12 12 (fun h => 2) fun h => Tropic.Op.sub q12 2 (Scale.v root))
     (Tropic.fork q12 14 (fun h => Tropic.Step.cost q12 q15) fun h => q20)))) (@Tropic.fork q12 (nat_lit 23) (Tropic.fork q12 19 (Tropic.fork q12 17 (Tropic.fork q12 16 (fun h => q27) fun h => Scale.R.val r) (Tropic.fork q12 18 (fun h =>
     q29) fun h => q28)) (Tropic.fork q12 21 (Tropic.fork q12 20 (fun h => Scale.R.val (q8 / dim W) - Scale.R.val (readPair Y {i} ∅)) fun h => Scale.R.val (readPair Y {i} ∅)) (Tropic.fork q12 22 (fun h => Tropic.Op.neg q12 (Scale.R.val
     (q8 / dim W) - Scale.R.val (readPair Y {i} ∅))) fun h => q16))) (@Tropic.fork q12 (nat_lit 27) (Tropic.fork q12 25 (Tropic.fork q12 24 (fun h => Tropic.Op.sub q12 |Scale.R.val (q8 / dim W - readPair Y {i} ∅)| (Tropic.Op.neg q12
     (Scale.R.val (q8 / dim W) - Scale.R.val (readPair Y {i} ∅)))) fun h => |Scale.R.val (q8 / dim W - readPair Y {i} ∅)|) (Tropic.fork q12 26 (fun h => Tropic.Op.sub q12 |Scale.R.val (q8 / dim W - readPair Y {i} ∅)| q30) fun h => q30))
     (@Tropic.fork q12 (nat_lit 29) (@Tropic.fork q12 (nat_lit 28) (fun (x46 : ℕ) => @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val r) (@Scale.R.val G 100000)) (fun (x46 : ℕ) =>
     @Tropic.Op.sub q12 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val r) (@Scale.R.val G 100000)) (Scale.R.val (readPair Y {i} ∅)))) (Tropic.fork q12 30 (fun h => q32) fun h =>
     Tropic.Op.inv q12 q32)))))
   have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q33 1 q13 8000003 rfl rfl)
   have q35 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q34)
   have q36 := Tropic.spot_intro q12 q33 3 (hnatCast Current.base) 8000003 rfl rfl
   let q38 := Tropic.Step.two q12
   let q40 := Q 509999999
   have q41 := @Iff.mp _ (¬Tropic.Cmp q12 q40 q15 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
   have q42 := Tropic.Mag.ofUnit _ _ q40 _ (Tropic.Mag.negUnit _ _ _ q34)
   have q47 := Tropic.Mag.ofUnit _ _ q40 _ q34
   have q49 := fun (q39 : Tropic.Cmp q12 q38 (Tropic.Step.cost q12 q15) q13) => have q43 := (Tropic.Mag.plus _ _ _ _ q42 _ (@Tropic.Mag.weak q12 q33 q40 q38 _ _ (@Tropic.spot_intro q12 q33 14 _ 8000003 rfl rfl) q13 _
     (Tropic.spot_intro q12 q33 1 q13 8000003 rfl rfl) q39 (@Tropic.Step.cmp_link q12 q38 q15 _ (@Tropic.Step.cost_lb q12 q15) q18) (@Tropic.Mag.twoMark q12 q40)) :); have q44 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q12 q33 14 _ 8000003 rfl rfl) _ q43 (@Tropic.checked q12 q33 _ 8000003 rfl rfl) :); have q45 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q33 14 _ 8000003 rfl rfl) q44 :);
     have q46 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.weak q12 q33 q40 q38 q15 _ (Tropic.spot_intro q12 q33 8 q15 8000003 rfl rfl) _ _ (@Tropic.spot_intro q12 q33 14 _ 8000003 rfl rfl) (@Tropic.Step.cost_lb q12 q15) q18
     (@Tropic.Mag.twoMark q12 q40)) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q33 1 q13 8000003 rfl rfl) _ _ (Tropic.spot_intro q12 q33 8 q15 8000003 rfl rfl) q41 q19 _ (Tropic.Mag.plus _ _ _ _ q47 _ q46)
     (@Tropic.checked q12 q33 _ 8000003 rfl rfl) :); (Tropic.Mag.finish _ _ q48 :)
   have q50 := Tropic.Mag.ofUnit _ _ q38 _ (Tropic.Mag.negUnit _ _ _ q34)
   have q53 := fun (q51 : Tropic.Good q12 false false q22) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q51)
   have q59 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q12 q33 _ (@Tropic.Lin.radd q12 q33 _ _ (@Tropic.spot_intro q12 q33 7 _ 8000003 rfl rfl) q15 _ (Tropic.spot_intro q12 q33 8 q15 8000003 rfl rfl) _ _ q36
     (@Tropic.Op.subRow q12 _ q15)))
   have q60 := Tropic.spot_intro q12 q33 7 (Tropic.Op.sub q12 (hnatCast Current.base) q15) 8000003 rfl rfl
   have q61 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q12 _ q15) base_cast)
   have q64 := fun (q58 : ¬Tropic.Cmp q12 q38 q15 (hnatCast Current.base)) => have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q36 q58) (Tropic.Pack.spot
     (Nat.pow 8000003 7)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q60 q61) :); (Tropic.Lin.finish q12 q33 true q15 true (Tropic.Pack.spot (Nat.pow 8000003 8)) (Tropic.spot_intro q12 q33 8 q15 8000003 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000003 7)) (Tropic.Pack.spot (Nat.pow 8000003 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 8000003 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 3))) (Tropic.Pack.spot (Nat.pow 8000003 7))))
                                                                             (Tropic.Lin.plus _ _ _ _ _ q59 _ q62) 0 (@Tropic.checked q12 q33 _ 8000003 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q12 q16 q15) (@And.left _ _
     (@Slack_growth _))) :)
   have q65 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q18
   have q66 := Tropic.Mag.weak _ _ _ q38 _ _ q36 _ _ (Tropic.spot_intro q12 q33 2 q22 8000003 rfl rfl) (Tropic.Step.cost_lb q12 (hnatCast Current.base)) q65 (Tropic.Mag.rootMark q12 q38)
   have q67 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q33 8 q15 8000003 rfl rfl) _ _ q36 (Classical.byContradiction q64) q18 (Tropic.Mag.rootMark q12 q38)
   have q73 := fun (q37 : Tropic.Cmp q12 q38 q22 q13) => have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q33 2 q22 8000003 rfl rfl) _ _ (Tropic.spot_intro q12 q33 1 q13 8000003 rfl rfl) q37 q53
     (Tropic.Mag.rootMark q12 q38) :); have q55 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q33 2 q22 8000003 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q50 _ q54) (@Tropic.checked q12 q33 _ 8000003 rfl rfl) :);
     have q56 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q12 q33 2 q22 8000003 rfl rfl) q55 :); have q57 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q12 q33 q38 q38 _ _ (@Tropic.spot_intro q12 q33 14 _ 8000003 rfl rfl) q15 _
     (Tropic.spot_intro q12 q33 8 q15 8000003 rfl rfl) (@Tropic.Step.cost_ub q12 q15 q49) (@Tropic.Step.cmp_link q12 q38 q15 _ (@Tropic.Step.cost_lb q12 q15) q18) (@Tropic.Mag.rootMark q12 q38)) _ q56 :);
     have q68 := (Tropic.Mag.plus _ _ _ _ q57 _ (Tropic.Mag.plus _ _ _ _ q66 _ q67) :); have q69 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q12 q33 14 _ 8000003 rfl rfl) _ q68 (@Tropic.checked q12 q33 _ 8000003 rfl rfl) :);
     have q70 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q33 14 _ 8000003 rfl rfl) q69 :); have q71 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q34) _ q70 :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q33 1 q13 8000003 rfl rfl) _ _ (@Tropic.spot_intro q12 q33 14 _ 8000003 rfl rfl) q49 q19 _ q71 (@Tropic.checked q12 q33 _ 8000003 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :)
   have q74 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q12 q33 2 q22 8000003 rfl rfl) _ _ q36 (Tropic.Step.cost_ub _ _ q73) q53 (Tropic.Mag.twoMark q12 (Scale.v G))
   have q75 := Tropic.spot_intro q12 q33 10 (Scale.v root) 8000003 rfl rfl
   have q77 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q12 1000000)
   have q78 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q33 11 q25 8000003 rfl rfl) _ _ (Tropic.spot_intro q12 q33 1 q13 8000003 rfl rfl) _ _ q77
   have q79 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q78) 2
   have q80 := Tropic.Lin.rzPlus _ _ _ q79 _ (@Tropic.Lin.rzPlus q12 q33 _ (@Tropic.Lin.rscale q12 q33 _ _ (@Tropic.spot_intro q12 q33 12 _ 8000003 rfl rfl) q13 _ (Tropic.spot_intro q12 q33 1 q13 8000003 rfl rfl) 1 2
     (@Tropic.Op.castRow q12 2)) _ (@Tropic.Lin.radd q12 q33 _ _ (@Tropic.spot_intro q12 q33 13 _ 8000003 rfl rfl) _ _ q75 _ _ (@Tropic.spot_intro q12 q33 12 _ 8000003 rfl rfl) (@Tropic.Op.subRow q12 _ _)))
   have q81 := Tropic.spot_intro q12 q33 13 (Tropic.Op.sub q12 2 (Scale.v root)) 8000003 rfl rfl
   have q82 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 2 (Scale.v root))) (Tropic.Op.leSub q12 2 (Scale.v root)) (Scale.two_le (SlackS 700000000))
   have q86 := fun (q76 : ¬Tropic.Promo q12 true q25 (Scale.v root)) => have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 10))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q75 q76) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 8000003 13))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q81 q82) :); have q84 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q80) _ q83 :);
     (Tropic.Lin.finish q12 q33 true q25 true (Tropic.Pack.spot (Nat.pow 8000003 11)) (Tropic.spot_intro q12 q33 11 q25 8000003 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000003 11)) 1000000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000003 1)) 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 8000003 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000003 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000003 13)) (Tropic.Pack.spot (Nat.pow 8000003 10)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 12)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 13))))) q84 1999999
        (@Tropic.checked q12 q33 _ 8000003 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q77) :)
   have q87 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q86)
   have q90 := fun (q88 : Tropic.Good q12 false false q25) => Tropic.Op.scalePos _ _ _ _ q77 (Tropic.Step.of_zero _ _ true q88)
   have q91 := Tropic.Mag.weak _ _ _ _ _ _ q75 _ _ (Tropic.spot_intro q12 q33 1 q13 8000003 rfl rfl) (root_le h) (Tropic.Step.cmp_link _ q38 _ _ q87 q90) (Tropic.Mag.rootMark q12 (Scale.v G))
   have q95 := fun (q93 : Tropic.Good q12 false false q24) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q93)
   have q104 := fun (q92 : Tropic.Cmp q12 q38 q24 q13) => have q96 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q33 9 q24 8000003 rfl rfl) _ _ (Tropic.spot_intro q12 q33 1 q13 8000003 rfl rfl) q92 q95
     (Tropic.Mag.rootMark q12 q38) :); have q97 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q33 9 q24 8000003 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q50 _ q96) (@Tropic.checked q12 q33 _ 8000003 rfl rfl) :);
     have q98 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q33 8 q15 8000003 rfl rfl) _ _ (Tropic.spot_intro q12 q33 1 q13 8000003 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q18 q97 :); have q99 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q12 q33 q38 q38 _ _ (@Tropic.spot_intro q12 q33 14 _ 8000003 rfl rfl) q15 _ (Tropic.spot_intro q12 q33 8 q15 8000003 rfl rfl) (@Tropic.Step.cost_ub q12 q15 q49) (@Tropic.Step.cmp_link q12 q38 q15 _
     (@Tropic.Step.cost_lb q12 q15) q18) (Tropic.Mag.rootMark q12 q38)) _ q98 :); have q100 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q12 q33 14 _ 8000003 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q50 _ q99)
     (@Tropic.checked q12 q33 _ 8000003 rfl rfl) :); have q101 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q33 14 _ 8000003 rfl rfl) q100 :); have q102 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q34) _ q101 :);
     have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q33 1 q13 8000003 rfl rfl) _ _ (@Tropic.spot_intro q12 q33 14 _ 8000003 rfl rfl) q49 q19 _ q102 (@Tropic.checked q12 q33 _ 8000003 rfl rfl) :);
     (Tropic.Mag.finish _ _ q103 :)
   have q105 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q12 q33 9 q24 8000003 rfl rfl) _ _ q75 (Tropic.Step.cost_ub _ _ q104) q95 (Tropic.Mag.twoMark q12 (Scale.v G))
   have q106 := Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.plus _ _ _ _ q91 _ q105)
   have q107 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q33 9 q24 8000003 rfl rfl) _ q106 (@Tropic.checked q12 q33 _ 8000003 rfl rfl)
   have q108 := Tropic.Mag.weak _ _ _ _ _ _ q36 _ _ (Tropic.spot_intro q12 q33 1 q13 8000003 rfl rfl) (@And.right _ _ root_cmp) q65 q107
   have q109 := Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.plus _ _ _ _ q74 _ q108)
   have q110 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q12 _ 2 _ 8000003 rfl rfl) _ q109 (@Tropic.checked q12 q33 _ 8000003 rfl rfl)
   have q111 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q12 q33 2 q22 8000003 rfl rfl) q110
   have q112 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ _ _ (@Tropic.Mag.ofOne q12 _ _ (@Tropic.spot_intro q12 _ 1 q13 8000003 rfl rfl))) _ (Tropic.Mag.times _ _ _ _ q111 100)
   have q115 := Tropic.spot_intro q12 q33 5 (Tropic.Op.sub q12 q9 q23) 8000003 rfl rfl
   have q116 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q12 q9 q23) cols_cast)
   have q121 := Tropic.Lin.ofZero _ _ true q23 _ (@Tropic.Lin.rzNeg q12 q33 _ (@Tropic.Lin.radd q12 q33 _ _ q115 q23 _ (Tropic.spot_intro q12 q33 4 q23 8000003 rfl rfl) q9 _ (Tropic.spot_intro q12 q33 6 q9 8000003 rfl rfl)
     (@Tropic.Op.subRow q12 q9 q23)))
   have q123 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q12 q9 q23) cols_cast)
   have q127 := fun (q125 : Tropic.Good q12 true true q23) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q18 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q12 _ q23 99 rfl) (@Tropic.Step.sign_zero q12 q23
     (@Tropic.Step.pow_even q12 _ q23 50 rfl) q125))
   have q129 := fun (q120 : ¬Tropic.Cmp q12 q38 q23 q9) => have q122 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q33 6 q9 8000003 rfl rfl) q120 :); have q124 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 8000003 6))) q122 (Tropic.Pack.spot (Nat.pow 8000003 5)) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q115 q123) :);
     (Tropic.Lin.finish q12 q33 true q23 true (Tropic.Pack.spot (Nat.pow 8000003 4)) (Tropic.spot_intro q12 q33 4 q23 8000003 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 8000003 5)) (Tropic.Pack.spot (Nat.pow 8000003 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 6))) (Tropic.Pack.spot
        (Nat.pow 8000003 5)))) (Tropic.Lin.plus _ _ _ _ _ q121 _ q124) 0 (@Tropic.checked q12 q33 _ 8000003 rfl rfl) q127 :)
   have q132 := fun (q130 : Tropic.Good q12 false false q23) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q18 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q12 _ q23 99 rfl) q130)
   have q135 := fun (q119 : Tropic.Good q12 true true q9) => have q133 := (Tropic.Step.sign_zero q12 q9 (trop_hnatCast cols) q119 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q129) q132 q133 :)
   have q137 := fun (q113 : ¬Tropic.Cmp q12 q38 q9 q23) => have q114 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q33 4 q23 8000003 rfl rfl) q113 :); have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 8000003 4))) q114 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 5))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q115 q116) :); have q118 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q33 _ q9 _
     (@Tropic.Lin.radd q12 q33 _ _ (@Tropic.spot_intro q12 q33 5 _ 8000003 rfl rfl) q23 _ (Tropic.spot_intro q12 q33 4 q23 8000003 rfl rfl) q9 _ (Tropic.spot_intro q12 q33 6 q9 8000003 rfl rfl) (@Tropic.Op.subRow q12 q9 q23))) _ q117 :);
     (Tropic.Lin.finish q12 q33 true q9 true (Tropic.Pack.spot (Nat.pow 8000003 6)) (Tropic.spot_intro q12 q33 6 q9 8000003 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000003 5))
        (Tropic.Pack.spot (Nat.pow 8000003 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 4))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 8000003 5))))) q118 0 (@Tropic.checked q12 q33 _ 8000003 rfl rfl) q135 :)
   have q138 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q129) q132
   have q139 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q33 6 q9 8000003 rfl rfl) _ _ (Tropic.spot_intro q12 q33 4 q23 8000003 rfl rfl) (Classical.byContradiction q137) q138 (Tropic.Mag.twoMark q12 (Scale.v G))
   have q140 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q33 _ _ (@Tropic.Mag.ofPow q12 q33 _ _ q36 q23 _ (@Tropic.spot_intro q12 q33 4 q23 8000003 rfl rfl) 100 rfl q65)) _ q139
   have q141 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q33 _ _ (@Tropic.Mag.weak q12 q33 _ q38 _ _ q36 q22 _ (Tropic.spot_intro q12 q33 2 q22 8000003 rfl rfl) (Tropic.Step.cost_lb q12 (hnatCast Current.base)) q65
     (Tropic.Mag.twoMark q12 (Scale.v G))) 100) _ q140
   have q143 := fun (q10 : ¬Tropic.Cmp q12 (Scale.v G) q9 q13) => have q142 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 _ 1 q13 8000003 rfl rfl) _ _ (@Tropic.spot_intro q12 _ 6 q9 8000003 rfl rfl) q10 q19 _
     (Tropic.Mag.plus _ _ _ _ q112 _ q141) (@Tropic.checked q12 q33 _ 8000003 rfl rfl) :); (Tropic.Mag.finish _ _ q142 :)
   have q144 := Tropic.Op.impApp _ _ (@Scale.res_approx G q9) (Classical.byContradiction q143)
   have q145 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v G) q13 q21) (@Iff.refl _) q144
   have q147 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q33 0 q21 8000003 rfl rfl) _ _ (Tropic.spot_intro q12 q33 15 q20 8000003 rfl rfl) _ _ (Tropic.spot_intro q12 q33 6 q9 8000003 rfl rfl) (Tropic.Op.subRow q12 q9 q20)
   have q148 := Tropic.Lin.rzPlus _ _ _ q147 _ (@Tropic.Lin.rzNeg q12 q33 _ (@Tropic.Lin.radd q12 q33 _ _ q115 q23 _ (Tropic.spot_intro q12 q33 4 q23 8000003 rfl rfl) q9 _ (Tropic.spot_intro q12 q33 6 q9 8000003 rfl rfl)
     (@Tropic.Op.subRow q12 q9 q23)))
   have q159 := Tropic.spot_intro q12 q33 17 (Scale.R.val r) 8000003 rfl rfl
   have q163 := fun (q160 : Tropic.Good q12 false false (Scale.R.val r)) => have q161 := (Tropic.Step.of_zero q12 (Scale.R.val r) true q160 :);
     (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val r)) (¬Tropic.Good q12 true true (Scale.R.val r)) (Tropic.Op.ltNot q12 q16 (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) (Charge.pos (charge h))) q161 :)
   have q169 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q12 q33 q40 _ (@Tropic.Mag.negUnit q12 q33 _ (@Tropic.Mag.ofPow q12 q33 _ _ q36 q23 _ (Tropic.spot_intro q12 q33 4 q23 8000003 rfl rfl) 100 rfl q65))) 8
   have q175 := Tropic.Op.flipMul q12 (Scale.R.val r) q25 q27 (Tropic.Op.divRow q12 (Scale.R.val r) 1000000)
   have q176 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q33 16 q27 8000003 rfl rfl) _ _ q159 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q175 q77)
   have q177 := Tropic.Lin.ofZero _ _ true (Scale.R.val r) _ q176
   have q181 := fun (q174 : ¬Tropic.Promo q12 true (Scale.R.val r) q27) => have q178 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q33 16 q27 8000003 rfl rfl) q174 :); have q179 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 8000003 16))) q178 1000000 :); (Tropic.Lin.finish q12 q33 true (Scale.R.val r) true (Tropic.Pack.spot (Nat.pow 8000003 17)) q159 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                  (Nat.pow 8000003 16)) 1000000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000003 17)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 8000003 16))) 1000000)) (Tropic.Lin.plus _ _ _ _ _ q177 _ q179) 0 (@Tropic.checked q12 q33 _ 8000003 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q12 q16 (Scale.R.val r))
     (Iff.mp (@RTrop.lt G 0 r) (Charge.pos (charge h)))) :)
   have q182 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q181)
   have q183 := Tropic.Mag.weak _ _ _ q38 _ _ q159 _ _ (Tropic.spot_intro q12 q33 16 q27 8000003 rfl rfl) q182 q163 (Tropic.Mag.twoMark q12 q40)
   have q188 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q33 _ (@Tropic.Lin.radd q12 q33 q29 _ (Tropic.spot_intro q12 q33 18 q29 8000003 rfl rfl) q28 _ (Tropic.spot_intro q12 q33 19 q28 8000003 rfl rfl) q27 _
     (Tropic.spot_intro q12 q33 16 q27 8000003 rfl rfl) (@Tropic.Op.subRow q12 q27 q28))) 1000000
   have q189 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q33 _ q176) _ q188
   have q190 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q33 _ (@Tropic.Lin.radd q12 q33 _ _ (@Tropic.spot_intro q12 q33 20 _ 8000003 rfl rfl) _ _ (@Tropic.spot_intro q12 q33 21 _ 8000003 rfl rfl) q28 _
     (Tropic.spot_intro q12 q33 19 q28 8000003 rfl rfl) (@Tropic.Op.subRow q12 q28 _))) 100000
   have q191 := Tropic.Lin.rzPlus _ _ _ q190 _ (@Tropic.Lin.rzTimes q12 q33 _ (@Tropic.Lin.radd q12 q33 _ _ (@Tropic.spot_intro q12 q33 22 _ 8000003 rfl rfl) _ _ (@Tropic.spot_intro q12 q33 20 _ 8000003 rfl rfl) q16 _
     (@Tropic.spot_intro q12 q33 23 q16 8000003 rfl rfl) (@Tropic.Op.negRow q12 _)) 100000)
   have q192 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q33 _ (@Tropic.Lin.radd q12 q33 _ _ (@Tropic.spot_intro q12 q33 24 _ 8000003 rfl rfl) _ _ (@Tropic.spot_intro q12 q33 22 _ 8000003 rfl rfl) _ _
     (@Tropic.spot_intro q12 q33 25 _ 8000003 rfl rfl) (@Tropic.Op.subRow q12 _ _))) 100000
   have q193 := Tropic.Lin.rzPlus _ _ _ q192 _ (@Tropic.Lin.rzTimes q12 q33 _ (@Tropic.Lin.radd q12 q33 _ _ (@Tropic.spot_intro q12 q33 26 _ 8000003 rfl rfl) q30 _ (Tropic.spot_intro q12 q33 27 q30 8000003 rfl rfl) _ _
     (@Tropic.spot_intro q12 q33 25 _ 8000003 rfl rfl) (@Tropic.Op.subRow q12 _ q30)) 100000)
   have q194 := Tropic.spot_intro q12 q33 28 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val r) (@Scale.R.val G 100000)) 8000003 rfl rfl
   have q195 := Tropic.Op.flipMul q12 (Scale.R.val r) (Tropic.Op.inv q12 100000) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val r) (@Scale.R.val G 100000)) (Tropic.Op.divRow q12
     (Scale.R.val r) 100000)
   have q196 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q12 100000)
   have q197 := Tropic.Lin.rscale _ _ _ _ q194 _ _ q159 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q195 q196)
   have q198 := Tropic.Lin.rzPlus _ _ _ q197 _ (@Tropic.Lin.rzTimes q12 q33 _ (@Tropic.Lin.radd q12 q33 _ _ (@Tropic.spot_intro q12 q33 29 _ 8000003 rfl rfl) _ _ (@Tropic.spot_intro q12 q33 21 _ 8000003 rfl rfl) _ _ q194
     (@Tropic.Op.subRow q12 _ _)) 100000)
   have q199 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q189 _ q191) _ (Tropic.Lin.rzPlus _ _ _ q193 _ q198)
   have q200 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q16)
   have q201 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q12 q33 23 q16 8000003 rfl rfl) q200
   have q202 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 8000003 23)) q201 100000
   have q209 := Tropic.Lin.ofGood _ _ true q28 false _ _ (@Tropic.spot_intro q12 q33 24 _ 8000003 rfl rfl) (@Tropic.Op.maxY q12 _ _)
   have q210 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 8000003 24)) q209 100000
   have q213 := Tropic.spot_intro q12 q33 26 (Tropic.Op.sub q12 |Scale.R.val (q8 / dim W - readPair Y {i} ∅)| q30) 8000003 rfl rfl
   have q214 := @Iff.mp (Scale.R.val |q8 / dim W - readPair Y {i} ∅| ≤ Scale.R.val (r / Scale.res G q9 ^ 8) :) (Tropic.Good q12 true true (Tropic.Op.sub q12 |Scale.R.val (q8 / dim W - readPair Y {i} ∅)| q30)) (@Tropic.Op.leSub q12 _ q30)
     (@Iff.mp _ _ (@RTrop.le G _ _) e)
   have q215 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 26))) (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q213 q214) 100000
   have q216 := Tropic.spot_intro q12 q33 29 (@Tropic.Op.sub q12 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val r) (@Scale.R.val G 100000)) (Scale.R.val (readPair Y {i} ∅))) 8000003 rfl rfl
   have q217 := @Iff.mp (Scale.R.val (r / 100000) ≤ Scale.R.val (readPair Y {i} ∅)) (@Tropic.Good q12 true true (@Tropic.Op.sub q12 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val r)
     (@Scale.R.val G 100000)) (Scale.R.val (readPair Y {i} ∅)))) (@Tropic.Op.leSub q12 _ _) (@Iff.mp _ _ (@RTrop.le G _ _) v)
   have q218 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 29))) (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q216 q217) 100000
   have q232 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q181)
   have q237 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro q12 q33 23 q16 8000003 rfl rfl) q200
   have q238 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 8000003 23)) q237 100000
   have q240 := Tropic.Lin.ofZero _ _ true q27 _ (@Tropic.Lin.rzPlus q12 q33 _ (@Tropic.Lin.rzPlus q12 q33 _ (@Tropic.Lin.rzNeg q12 q33 _ q176) _ q191) _ (Tropic.Lin.rzPlus _ _ _ q193 _ q198))
   have q241 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q12 q33 23 q16 8000003 rfl rfl) q200
   have q242 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 8000003 23)) q241 100000
   have q246 := Tropic.Lin.ofGood _ _ true q27 false _ _ (@Tropic.spot_intro q12 q33 24 _ 8000003 rfl rfl) (@Tropic.Op.maxY q12 _ _)
   have q247 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 8000003 24)) q246 100000
   have q255 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 26))) (@Tropic.Lin.ofGood q12 q33 _ q27 _ _ _ q213 q214) 100000
   have q256 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 29))) (@Tropic.Lin.ofGood q12 q33 _ q27 _ _ _ q216 q217) 100000
   have q263 := Tropic.Lin.ofGood _ _ true q29 false _ _ (@Tropic.spot_intro q12 q33 24 _ 8000003 rfl rfl) (@Tropic.Op.maxY q12 _ _)
   have q264 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 8000003 24)) q263 100000
   have q267 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 26))) (@Tropic.Lin.ofGood q12 q33 _ q29 _ _ _ q213 q214) 100000
   have q268 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 29))) (@Tropic.Lin.ofGood q12 q33 _ q29 _ _ _ q216 q217) 100000
   have q276 := Tropic.Op.leSub q12 q27 q28
   have q293 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q12 q33 2 q22 8000003 rfl rfl)
   have q294 := Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.times _ _ _ _ q293 100)
   have q298 := Tropic.checked q12 q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000003 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 8000003 1))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000003 2)) 100)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000003 3)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 8000003 2)))) 100) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000003 3)) 100) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 4))))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 8000003 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 4)))))))) 8000003 rfl rfl
   have q300 := fun (q1 : ¬r / 1000000 ≤ q8 / dim W) => have q205 := (fun (q203 : ¬Tropic.Good q12 true false q29) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) (@Iff.mpr _ _ (@Tropic.Op.leSub q12 q27 q28)
     (@Tropic.Step.sign_cover q12 q29 q203))) :); have q206 := (Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q12 q33 18 q29 8000003 rfl rfl) (Classical.byContradiction q205) :); have q207 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.spot (Nat.pow 8000003 18)) q206 1000000 :); have q208 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q28 _ q199) _ (Tropic.Lin.plus _ _ _ _ _ q202 _ q207) :); have q272 := (fun
     (q270 : Tropic.Good q12 true true q29) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) (@Iff.mpr _ _ (@Tropic.Op.leSub q12 q27 q28) q270)) :); have q280 := (fun (q275 : Tropic.Good q12 false false q29) =>
     have q277 := (Tropic.Step.of_zero _ _ true q275 :); have q278 := ((Iff.mpr q276 (by exact_mod_cast q277) : (Scale.R.val (r / 1000000) ≤ Scale.R.val (q8 / dim W))) :); have q279 := (Iff.mpr (@RTrop.le G (r / 1000000)
     (q8 / dim W)) q278 :); (q1 q279 :) :); have q285 := (fun (q149 : Tropic.Promo q12 true q23 q20) => have q150 := (Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.promo_cmp _ _ _ _ q149) q132 :); have q151 := (Tropic.Mag.ofPow _ _ _ _
     (Tropic.spot_intro q12 q33 15 q20 8000003 rfl rfl) _ _ (Tropic.spot_intro q12 q33 30 q32 8000003 rfl rfl) _ rfl q150 :); have q152 := (Tropic.Mag.ofUnit _ _ q40 _ (Tropic.Mag.negUnit _ _ _ q151) :);
     have q153 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q47 800) _ q152 :); have q156 := (fun (q154 : Tropic.Good q12 false false q32) => Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.promo_cmp _ _ _ _ q149) q132 (@Iff.mp _ _
     (@Tropic.Step.pow_zero_link q12 q20 q32 7 rfl) q154) :); have q157 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q12 q33 30 q32 8000003 rfl rfl) _ _ (@Tropic.spot_intro q12 q33 31 _ 8000003 rfl rfl) rfl q156 :);
     have q158 := (Tropic.Mag.ofUnit _ _ q40 _ (Tropic.Mag.negUnit _ _ _ q157) :); have q166 := (fun (q164 : Tropic.Good q12 false false (Tropic.Op.inv q12 q32)) => Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.promo_cmp _ _ _ _ q149) q132
     (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q12 q20 q32 7 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q12 q32 _ rfl _ _) q164)) :); have q167 := (Tropic.Step.prod_nz q12 (Scale.R.val r) (Tropic.Op.inv q12 q32) q30 (Tropic.Op.divRow q12
     (Scale.R.val r) q32) q163 q166 :); have q168 := (Tropic.Mag.ofMul _ _ _ _ q159 _ _ (@Tropic.spot_intro q12 q33 31 _ 8000003 rfl rfl) _ _ (Tropic.spot_intro q12 q33 27 q30 8000003 rfl rfl) (Tropic.Op.divRow q12
     (Scale.R.val r) q32) q167 :); have q170 := (Tropic.Mag.ofUnit _ _ q40 _ q168 :); have q171 := (Tropic.Mag.plus _ _ _ _ q158 _ (Tropic.Mag.plus _ _ _ _ q170 _ q169) :); have q172 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q12 q33 q40 _ (@Tropic.Mag.weak q12 q33 q40 q38 q15 _ (Tropic.spot_intro q12 q33 8 q15 8000003 rfl rfl) _ _ q36 (Classical.byContradiction q64) q18 (@Tropic.Mag.twoMark q12 q40)) 800) _
     (@Tropic.Mag.times q12 q33 q40 _ (@Tropic.Mag.weak q12 q33 q40 q38 q23 _ (Tropic.spot_intro q12 q33 4 q23 8000003 rfl rfl) q20 _ (Tropic.spot_intro q12 q33 15 q20 8000003 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q149) q132
     (@Tropic.Mag.twoMark q12 q40)) 8) :); have q173 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q33 q40 _ (@Tropic.Mag.strong q12 q33 q40 q40 q13 _ (Tropic.spot_intro q12 q33 1 q13 8000003 rfl rfl) q15 _
     (Tropic.spot_intro q12 q33 8 q15 8000003 rfl rfl) q41 q19) 799) _ q172 :); have q227 := (fun (q185 : Tropic.Promo q12 true q27 q28) => have q186 := (Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q12 q33 16 q27 8000003 rfl rfl) _ _
     (Tropic.spot_intro q12 q33 19 q28 8000003 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q185) (Tropic.Step.cmp_link _ q38 _ _ q182 q163) (Tropic.Mag.twoMark q12 q40) :); have q221 := (fun (q187 : ¬Tropic.Cmp q12 q38 q28 q30) =>
     have q211 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q33 27 q30 8000003 rfl rfl) q187 :); have q212 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 27))) q211 100000 :);
     have q219 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q210 _ q212) _ (Tropic.Lin.plus _ _ _ _ _ q215 _ q218) :); (Tropic.Lin.finish q12 q33 true q28 true (Tropic.Pack.spot (Nat.pow 8000003 19))
     (Tropic.spot_intro q12 q33 19 q28 8000003 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 8000003 16)) 1000000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000003 17)) 1)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000003 18))
     (Tropic.Pack.spot (Nat.pow 8000003 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 16))))) 1000000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 8000003 20)) (Tropic.Pack.spot (Nat.pow 8000003 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 19))))) 100000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000003 22))
     (Tropic.Pack.spot (Nat.pow 8000003 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 23)))) 100000))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 8000003 24)) (Tropic.Pack.spot (Nat.pow 8000003 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 25))))) 100000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 8000003 26)) (Tropic.Pack.spot (Nat.pow 8000003 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 25)))) 100000)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000003 28)) 100000)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000003 17)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000003 29)) (Tropic.Pack.spot (Nat.pow 8000003 21))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 8000003 28)))) 100000)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000003 23)) 100000) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000003 18)) 1000000))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000003 24)) 100000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 27))) 100000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 8000003 26))) 100000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 29))) 100000)))) (Tropic.Lin.plus _ _ _ _ _ q208 _ q219) 899999 (@Tropic.checked q12 q33 _ 8000003 rfl rfl)
     (Tropic.Step.promo_sign _ _ _ _ q185) :) :); have q222 := (Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.promo_cmp _ _ _ _ q185) (Tropic.Step.cmp_link _ q38 _ _ q182 q163) :); have q223 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q33 19 q28 8000003 rfl rfl) _ _ (Tropic.spot_intro q12 q33 27 q30 8000003 rfl rfl) (Classical.byContradiction q221) q222 (Tropic.Mag.twoMark q12 q40) :); have q224 := (Tropic.Mag.plus _ _ _ _ q183 _
     (Tropic.Mag.plus _ _ _ _ q186 _ q223) :); have q225 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q153 _ q171) _ (Tropic.Mag.plus _ _ _ _ q173 _ q224) :); have q226 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q33 1 q13 8000003 rfl rfl) _ _ (Tropic.spot_intro q12 q33 8 q15 8000003 rfl rfl) q41 q19 _ q225 (@Tropic.checked q12 q33 _ 8000003 rfl rfl) :); (Tropic.Mag.finish _ _ q226 :) :);
     have q228 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q33 19 q28 8000003 rfl rfl) q227 :); have q234 := (fun (q184 : ¬Tropic.Cmp q12 q38 q27 q29) => have q229 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q12 q33 18 q29 8000003 rfl rfl) q184 :); have q230 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 19))) q228 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 18))) q229 :);
     have q231 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q33 _ q27 _ (@Tropic.Lin.radd q12 q33 q29 _ (Tropic.spot_intro q12 q33 18 q29 8000003 rfl rfl) q28 _ (@Tropic.spot_intro q12 q33 19 q28 8000003 rfl rfl) q27 _
     (Tropic.spot_intro q12 q33 16 q27 8000003 rfl rfl) (@Tropic.Op.subRow q12 q27 q28))) _ q230 :); (Tropic.Lin.finish q12 q33 true q27 true (Tropic.Pack.spot (Nat.pow 8000003 16)) (Tropic.spot_intro q12 q33 16 q27 8000003 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000003 18)) (Tropic.Pack.spot (Nat.pow 8000003 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 16)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 8000003 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 18))))) q231 0 (@Tropic.checked q12 q33 _ 8000003 rfl rfl) q232 :) :); have q235 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q33 16 q27 8000003 rfl rfl) _ _ (Tropic.spot_intro q12 q33 18 q29 8000003 rfl rfl) (Classical.byContradiction q234) (Tropic.Step.cmp_link _ q38 _ _ q182 q163) (Tropic.Mag.twoMark q12 q40) :); have q252 := (fun
     (q248 : Tropic.Cmp q12 q38 q27 q30) => have q249 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q33 q40 _ (@Tropic.Mag.times q12 q33 q40 _ (@Tropic.Mag.strong q12 q33 q40 q40 q13 _
     (Tropic.spot_intro q12 q33 1 q13 8000003 rfl rfl) q15 _ (Tropic.spot_intro q12 q33 8 q15 8000003 rfl rfl) q41 q19) 799) _ (@Tropic.Mag.times q12 q33 q40 _ (@Tropic.Mag.weak q12 q33 q40 q38 q15 _
     (Tropic.spot_intro q12 q33 8 q15 8000003 rfl rfl) _ _ q36 (Classical.byContradiction q64) q18 (Tropic.Mag.twoMark q12 q40)) 800)) _ (@Tropic.Mag.plus q12 q33 q40 _ (@Tropic.Mag.times q12 q33 q40 _
     (@Tropic.Mag.weak q12 q33 q40 q38 q23 _ (Tropic.spot_intro q12 q33 4 q23 8000003 rfl rfl) q20 _ (Tropic.spot_intro q12 q33 15 q20 8000003 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q149) q132 (Tropic.Mag.twoMark q12 q40)) 8) _
     (@Tropic.Mag.plus q12 q33 q40 _ q183 _ (@Tropic.Mag.weak q12 q33 q40 q38 q27 _ (Tropic.spot_intro q12 q33 16 q27 8000003 rfl rfl) q30 _ (Tropic.spot_intro q12 q33 27 q30 8000003 rfl rfl) q248 (Tropic.Step.cmp_link _ q38 _ _ q182 q163)
     (Tropic.Mag.twoMark q12 q40)))) :); have q250 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q153 _ q171) _ q249 :); have q251 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q33 1 q13 8000003 rfl rfl) _ _
     (Tropic.spot_intro q12 q33 8 q15 8000003 rfl rfl) q41 q19 _ q250 (@Tropic.checked q12 q33 _ 8000003 rfl rfl) :); (Tropic.Mag.finish _ _ q251 :) :); have q253 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q12 q33 27 q30 8000003 rfl rfl) q252 :); have q254 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 27))) q253 100000 :); have q257 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q247 _ q254) _ (Tropic.Lin.plus _ _ _ _ _ q255 _ q256) :); have q259 := (fun (q239 : ¬Tropic.Good q12 true false q28) => have q243 := (Tropic.Lin.ofGood _ _ true q27 true _ _
     (Tropic.spot_intro q12 q33 19 q28 8000003 rfl rfl) (Tropic.Step.sign_cover _ _ q239) :); have q244 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 19))) q243 100000 :);
     have q245 := (Tropic.Lin.plus _ _ _ _ _ q240 _ (Tropic.Lin.plus _ _ _ _ _ q242 _ q244) :); (Tropic.Lin.finish q12 q33 true q27 true (Tropic.Pack.spot (Nat.pow 8000003 16)) (Tropic.spot_intro q12 q33 16 q27 8000003 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000003 16)) 1000000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 8000003 17)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000003 20)) (Tropic.Pack.spot (Nat.pow 8000003 21))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 8000003 19))))) 100000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000003 22)) (Tropic.Pack.spot (Nat.pow 8000003 20))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 8000003 23)))) 100000))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000003 24)) (Tropic.Pack.spot (Nat.pow 8000003 22)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 25))))) 100000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000003 26)) (Tropic.Pack.spot (Nat.pow 8000003 27))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 8000003 25)))) 100000)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000003 28)) 100000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000003 17)) 1)))
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000003 29)) (Tropic.Pack.spot (Nat.pow 8000003 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 28)))) 100000)))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000003 23)) 100000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 19))) 100000))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 8000003 24)) 100000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 27))) 100000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 26))) 100000)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 29))) 100000)))) (Tropic.Lin.plus _ _ _ _ _ q245 _ q257) 999999 (@Tropic.checked q12 q33 _ 8000003 rfl rfl) q232 :) :);
     have q260 := (Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro q12 q33 19 q28 8000003 rfl rfl) (Classical.byContradiction q259) :); have q261 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 8000003 19)) q260 900000 :);
     have q262 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q33 _ q29 _ q199) _ (Tropic.Lin.plus _ _ _ _ _ q238 _ q261) :); have q274 := (fun (q236 : ¬Tropic.Cmp q12 q38 q29 q30) =>
     have q265 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q33 27 q30 8000003 rfl rfl) q236 :); have q266 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 27))) q265 100000 :);
     have q269 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q264 _ q266) _ (Tropic.Lin.plus _ _ _ _ _ q267 _ q268) :); (Tropic.Lin.finish q12 q33 true q29 true (Tropic.Pack.spot (Nat.pow 8000003 18))
     (Tropic.spot_intro q12 q33 18 q29 8000003 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 8000003 16)) 1000000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000003 17)) 1)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000003 18))
     (Tropic.Pack.spot (Nat.pow 8000003 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 16))))) 1000000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 8000003 20)) (Tropic.Pack.spot (Nat.pow 8000003 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 19))))) 100000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000003 22))
     (Tropic.Pack.spot (Nat.pow 8000003 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 23)))) 100000))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 8000003 24)) (Tropic.Pack.spot (Nat.pow 8000003 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 25))))) 100000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 8000003 26)) (Tropic.Pack.spot (Nat.pow 8000003 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 25)))) 100000)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000003 28)) 100000)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000003 17)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000003 29)) (Tropic.Pack.spot (Nat.pow 8000003 21))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 8000003 28)))) 100000)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000003 23)) 100000) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000003 19)) 900000))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8000003 24)) 100000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 27))) 100000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 8000003 26))) 100000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 29))) 100000)))) (Tropic.Lin.plus _ _ _ _ _ q262 _ q269) 999999
     (@Tropic.checked q12 q33 _ 8000003 rfl rfl) q272 :) :); have q281 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q33 18 q29 8000003 rfl rfl) _ _ (Tropic.spot_intro q12 q33 27 q30 8000003 rfl rfl)
     (Classical.byContradiction q274) q280 (Tropic.Mag.twoMark q12 q40) :); have q282 := (Tropic.Mag.plus _ _ _ _ q183 _ (Tropic.Mag.plus _ _ _ _ q235 _ q281) :); have q283 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q153 _ q171) _
     (Tropic.Mag.plus _ _ _ _ q173 _ q282) :); have q284 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q33 1 q13 8000003 rfl rfl) _ _ (Tropic.spot_intro q12 q33 8 q15 8000003 rfl rfl) q41 q19 _ q283
     (@Tropic.checked q12 q33 _ 8000003 rfl rfl) :); (Tropic.Mag.finish _ _ q284 :) :); have q286 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q33 15 q20 8000003 rfl rfl) q285 :); have q287 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q23 _ q148) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 15))) q286 :); have q291 := (fun (q146 : ¬Tropic.Promo q12 true q23 q21) => have q288 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q12 q33 0 q21 8000003 rfl rfl) q146 :); have q289 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 0))) q288 (Tropic.Pack.spot (Nat.pow 8000003 5))
     (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q115 q123) :); (Tropic.Lin.finish q12 q33 true q23 true (Tropic.Pack.spot (Nat.pow 8000003 4)) (Tropic.spot_intro q12 q33 4 q23 8000003 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8000003 0)) (Tropic.Pack.spot (Nat.pow 8000003 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 8000003 5)) (Tropic.Pack.spot (Nat.pow 8000003 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8000003 15)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 8000003 0))) (Tropic.Pack.spot (Nat.pow 8000003 5)))) (Tropic.Lin.plus _ _ _ _ _ q287 _ q289) 0 (@Tropic.checked q12 q33 _ 8000003 rfl rfl) q127 :) :); have q292 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q291) :); have q295 := (Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q12 q33 4 q23 8000003 rfl rfl) _ _ (Tropic.spot_intro q12 q33 0 q21 8000003 rfl rfl) q292 q132 (Tropic.Mag.twoMark q12 (Scale.v G)) :);
     have q296 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q33 _ _ (@Tropic.Mag.negUnit q12 q33 _ (@Tropic.Mag.ofPow q12 q33 _ _ q36 q23 _ (Tropic.spot_intro q12 q33 4 q23 8000003 rfl rfl) 100 rfl q65))) _ q295 :);
     have q297 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q33 _ _ q74 100) _ q296 :); have q299 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q33 0 q21 8000003 rfl rfl) _ _
     (Tropic.spot_intro q12 q33 1 q13 8000003 rfl rfl) q145 (Tropic.Step.cmp_link _ q38 _ _ q292 q132) _ (Tropic.Mag.plus _ _ _ _ q294 _ q297) q298 :); (Tropic.Mag.finish _ _ q299 :)
   exact Classical.byContradiction q300)

set_option maxHeartbeats 4000000 in
theorem print_growth (S) :
    d2 (Z S) (Z ∅) / W.dim ≤ 2^100 * r * (cap G S + 1) := by
  have ly : Legal Y := h.legal
  have v : readPair Y S ∅ ≤ 12*dust r + 32*(cap G S * (2^80*r)) := by
    unfold readPair; (suffices q0 : ∀ (i : NSA.Obj.El Time), @LE.le (Scale.R G) _ (@ravg G Stream readPair._proof_1 readPair._proof_2 (fun (w : NSA.Obj.El Stream) => @ravg G Flip readPair._proof_3 readPair._proof_4 (fun
                        (b : NSA.Obj.El Flip) => @d2 G κ C V World readPair._proof_5 readPair._proof_6 (shortRead Y S i w b) (shortRead Y ∅ i w b)))) (12 * dust r + 32 * (cap G S * (2 ^ 80 * r))) from (by
                         set_option backward.isDefEq.respectTransparency false in
                         have q6 := @instAirProdObj _ _ (@instAirOfSmallRoot _ instSmallRootSize) (@instAirOfSmallRoot _ instSmallRootSize)
                         have q7 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ instSmallRootTime q6)
                         have q10 := @instHFiniteProdObj _ _ (instHFiniteHFin (short + 1)) (instHFiniteHFin (short + 1))
                         have q14 := @instNonemptyElProdObj _ _ instNonemptyElSize instNonemptyElSize
                         have q23 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                         have q24 := @instAirArrOfSmallRoot _ _ instSmallRootTime (@instAirOfSmallRoot _ q23)
                         have q28 := @instHFiniteArr _ _ (instHFiniteHFin rounds) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                         have q42 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                         have q43 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q23)
                         have q44 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q42 q43)
                         have q48 := @instNonemptyElProdObj _ _ (@tape_nonempty Col Row) (@tape_nonempty Col Row)
                         let q62 : (Space.{1}) := Space.witness (internalSpace Dyn)
                         have q63 := @testable_prod _ _ q44 q44
                         have q66 := @packet_nonempty (HFin rounds)
                         have q68 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Time) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Stream q1 :);
                           have q8 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q1) q4) (fun (q5 : NSA.Obj.El q1.obj) => q7) (plot_proof (fun (q5 : NSA.Obj.El q1.obj) => q7)) :); have q11 := (fun (q9 : NSA.Obj.El q1.obj) =>
                           @instHFiniteArr _ _ (instHFiniteHFin rounds) q10 :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ q8 q11 (plot_proof q11) :); have q15 := (fun (q13 : NSA.Obj.El q1.obj) => @instNonemptyElArr (HFin rounds) _ q14 :);
                           have q16 := (@Plot.app _ _ _ _ _ _ _ _ q12 q15 (plot_proof q15) :); have q65 := (fun (q17 : Probe) (q18 : NSA.Obj.El (Arr q17.obj q1.obj)) (q19 : NSA.Obj.El q17.obj → NSA.Obj.El Stream) (q20 : Plot q19) =>
                           have q21 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip q17 :); have q25 := (fun (q22 : NSA.Obj.El q17.obj) => @instTestableOfAir _ q24 :); have q26 := (@Plot.app _ _ _ _ _ _ _ _
                           (Plot.app (@legal_ravg.{0} G q17) q21) q25 (plot_proof q25) :); have q29 := (plot_proof (fun (q27 : NSA.Obj.El q17.obj) => q28) :); have q30 := (@Plot.app _ _ _ _ _ _ _ _ q26 (fun (q27 : NSA.Obj.El q17.obj) =>
                           q28) q29 :); have q32 := (fun (q31 : NSA.Obj.El q17.obj) => @packet_nonempty (HFin rounds) :); have q33 := (@Plot.app _ _ _ _ _ _ _ _ q30 q32 (plot_proof q32) :); have q61 := (fun (q34 : Probe) (q35 : NSA.Obj.El
                           (Arr q34.obj q17.obj)) (q36 : NSA.Obj.El q34.obj → NSA.Obj.El Flip) (q37 : Plot q36) => have q38 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q34 :); have q39 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                           (GermKit.U.standard Type)) World q34 :); have q40 := (Plot.app (Plot.app (@legal_d2 G κ C q34) q38) q39 :); have q45 := (fun (q41 : NSA.Obj.El q34.obj) => @testable_prod _ _ q44 q44 :);
                           have q46 := (@Plot.app _ _ _ _ _ _ _ _ q40 q45 (plot_proof q45) :); have q49 := (plot_proof (fun (q47 : NSA.Obj.El q34.obj) => q48) :); have q50 := (@Plot.app _ _ _ _ _ _ _ _ q46 (fun (q47 : NSA.Obj.El q34.obj) =>
                           q48) q49 :); have q51 := (Plot.app (Plot.app (@legal_shortRead G κ C q34) q38) (ly q34) :); have q52 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) S q34 :); have q53 := (Plot.app
                           (@legal_ieval_const q34.obj q17.obj q35 q34) (plot_id q34) :); have q54 := (Plot.app (@legal_ieval_const q17.obj q1.obj q18 q34) q53 :); have q55 := (Plot.app (Plot.app q51 q52) (Plot.app
                           (Plot.asLegal q3 q34) q54) :); have q56 := (Plot.app q55 (Plot.app (Plot.asLegal q20 q34) q53) :); have q57 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) ∅ q34 :); have q58 := (Plot.app (Plot.app q51 q57)
                           (Plot.app (Plot.asLegal q3 q34) q54) :); have q59 := (Plot.app q58 (Plot.app (Plot.asLegal q20 q34) q53) :); (Plot.app (Plot.app q50 (Plot.app q56 q37)) (Plot.app q59 q37) :) :); have q64 := (@plot_fun q17
                           (fun i => NSA.Obj.El Flip) (fun i x => Scale.R G) (internalSpace Dyn) q62 (fun i => instLawElInternalSpaceDyn Flip) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => d2 (shortRead Y S (q2
                           (ieval q18 i)) (q19 i) b) (shortRead Y ∅ (q2 (ieval q18 i)) (q19 i) b)) q61 :); (Plot.app q33 q64 :) :); have q67 := (@plot_fun q1 (fun i => NSA.Obj.El Stream) (fun i x => Scale.R G) (internalSpace Dyn) q62
                           (fun i => instLawElInternalSpaceDyn Stream) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i w => ravg fun b => d2 (shortRead Y S (q2 i) w b) (shortRead Y ∅ (q2 i) w b)) q65 :); (Plot.app q16 q67 :)
                         have q69 := @instHFiniteArr _ _ (instHFiniteHFin rounds) q10
                         have q70 := @instNonemptyElArr (HFin rounds) _ q14
                         have q71 := @legal_fun (NSA.Obj.El Time) (fun x => Scale.R G) (internalSpace Dyn) q62 (instLawElInternalSpaceDyn Time) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun w => ravg fun b => d2
                           (shortRead Y S i w b) (shortRead Y ∅ i w b)) q68
                         have q72 := instHFiniteHFin rounds
                         have q73 := @instTestableOfAir _ (@instAirOfSmallRoot _ instSmallRootTime)
                         have q74 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif Time)) q73
                         have q75 := @instModMassMeasure Time G (HDist.unif Time)
                         have q76 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Time) ravg (instSummatorRElReval (HDist.measure (HDist.unif Time))) (fun i => ravg fun w => ravg fun b => d2 (shortRead Y S i w b)
                           (shortRead Y ∅ i w b)) q71
                         have q77 := @instSupportSupp Time (HDist.measure (HDist.unif Time))
                         have q78 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q74 q75 _ q77
                         have q79 := @Scale.instIsStrictOrderedRingR G
                         exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q76 (@Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q74) _ rfl) True.intro q0)); intro; 
                                       (suffices q0 : (by rename_i qi1; exact (∀ (i : NSA.Obj.El Stream), @LE.le (Scale.R G) _ (@ravg G Flip readPair._proof_3 readPair._proof_4 (fun (b : NSA.Obj.El Flip) =>
                                                            @d2 G κ C V World readPair._proof_5 readPair._proof_6 (shortRead Y S qi1 i b) (shortRead Y ∅ qi1 i b))) (12 * dust r + 32 * (cap G S * (2 ^ 80 * r)))) : Prop) from (by
                                           rename_i qi1
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q6 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                                           have q7 := @instAirArrOfSmallRoot _ _ instSmallRootTime (@instAirOfSmallRoot _ q6)
                                           have q11 := @instHFiniteArr _ _ (instHFiniteHFin rounds) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                           have q25 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                                           have q26 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q6)
                                           have q27 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q25 q26)
                                           have q31 := @instNonemptyElProdObj _ _ (@tape_nonempty Col Row) (@tape_nonempty Col Row)
                                           have q43 := @testable_prod _ _ q27 q27
                                           have q45 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Stream) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip q1 :); have q8 := (fun
                                             (q5 : NSA.Obj.El q1.obj) => @instTestableOfAir _ q7 :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg G q1) q4) q8 (plot_proof q8) :); have q12 := (plot_proof (fun
                                             (q10 : NSA.Obj.El q1.obj) => q11) :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ q9 (fun (q10 : NSA.Obj.El q1.obj) => q11) q12 :); have q15 := (fun (q14 : NSA.Obj.El q1.obj) => @packet_nonempty
                                             (HFin rounds) :); have q16 := (@Plot.app _ _ _ _ _ _ _ _ q13 q15 (plot_proof q15) :); have q42 := (fun (q17 : Probe) (q18 : NSA.Obj.El (Arr q17.obj q1.obj))
                                             (q19 : NSA.Obj.El q17.obj → NSA.Obj.El Flip) (q20 : Plot q19) => have q21 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q17 :); have q22 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                             (GermKit.U.standard Type)) World q17 :); have q23 := (Plot.app (Plot.app (@legal_d2 G κ C q17) q21) q22 :); have q28 := (fun (q24 : NSA.Obj.El q17.obj) => @testable_prod _ _ q27 q27 :);
                                             have q29 := (@Plot.app _ _ _ _ _ _ _ _ q23 q28 (plot_proof q28) :); have q32 := (plot_proof (fun (q30 : NSA.Obj.El q17.obj) => q31) :); have q33 := (@Plot.app _ _ _ _ _ _ _ _ q29 (fun
                                             (q30 : NSA.Obj.El q17.obj) => q31) q32 :); have q34 := (Plot.app (Plot.app (@legal_shortRead G κ C q17) q21) (ly q17) :); have q35 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) S q17 :);
                                             have q36 := (@legal_auto _ _ _ (NSA.instAllLegalEl Time) qi1 q17 :); have q37 := (Plot.app (@legal_ieval_const q17.obj q1.obj q18 q17) (plot_id q17) :); have q38 := (Plot.app (Plot.app
                                             (Plot.app q34 q35) q36) (Plot.app (Plot.asLegal q3 q17) q37) :); have q39 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) ∅ q17 :); have q40 := (Plot.app (Plot.app (Plot.app q34 q39) q36)
                                             (Plot.app (Plot.asLegal q3 q17) q37) :); (Plot.app (Plot.app q33 (Plot.app q38 q20)) (Plot.app q40 q20) :) :); have q44 := (@plot_fun q1 (fun i => NSA.Obj.El Flip) (fun i x => Scale.R G)
                                             (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn Flip) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => d2 (shortRead Y S qi1 (q2 i) b)
                                             (shortRead Y ∅ qi1 (q2 i) b)) q42 :); (Plot.app q16 q44 :)
                                           have q46 := @packet_nonempty (HFin rounds)
                                           have q47 := @legal_fun (NSA.Obj.El Stream) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Stream) (fun x =>
                                             Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun b => d2 (shortRead Y S qi1 i b) (shortRead Y ∅ qi1 i b)) q45
                                           have q48 := @instHFiniteProdObj _ _ (instHFiniteHFin (short + 1)) (instHFiniteHFin (short + 1))
                                           have q49 := @instHFiniteArr _ _ (instHFiniteHFin rounds) q48
                                           have q50 := @instNonemptyElProdObj _ _ instNonemptyElSize instNonemptyElSize
                                           have q51 := @instNonemptyElArr (HFin rounds) _ q50
                                           have q52 := @instAirProdObj _ _ (@instAirOfSmallRoot _ instSmallRootSize) (@instAirOfSmallRoot _ instSmallRootSize)
                                           have q53 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ instSmallRootTime q52)
                                           have q54 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif Stream)) q53
                                           have q55 := @instModMassMeasure Stream G (HDist.unif Stream)
                                           have q56 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Stream) ravg (instSummatorRElReval (HDist.measure (HDist.unif Stream))) (fun i => ravg fun b => d2 (shortRead Y S qi1 i b)
                                             (shortRead Y ∅ qi1 i b)) q47
                                           have q57 := @instSupportSupp Stream (HDist.measure (HDist.unif Stream))
                                           have q58 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q54 q55 _ q57
                                           have q59 := @Scale.instIsStrictOrderedRingR G
                                           exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q56 (@Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q54) _ rfl) True.intro q0)); intro; 
                                                         (suffices q0 : (by rename_i qi1 qi2; exact (∀ (i : NSA.Obj.El Flip), @LE.le (Scale.R G) _ (@d2 G κ C V World readPair._proof_5 readPair._proof_6 (shortRead Y S qi1 qi2 i)
                                                                              (shortRead Y ∅ qi1 qi2 i)) (12 * dust r + 32 * (cap G S * (2 ^ 80 * r)))) : Prop) from (by
                                                             rename_i qi1 qi2
                                                             set_option backward.isDefEq.respectTransparency false in
                                                             have q7 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                                                             have q8 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                                                             have q9 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q8)
                                                             have q10 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q7 q9)
                                                             have q14 := @instNonemptyElProdObj _ _ (@tape_nonempty Col Row) (@tape_nonempty Col Row)
                                                             have q24 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Flip) (q3 : Plot q2) => have q4 := (Plot.app (@legal_d2 G κ C q1) (@legal_auto _ _ _
                                                               (@Obj.instAllLegal G κ C) V q1) :); have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) World q1 :); have q11 := (fun (q6 : NSA.Obj.El q1.obj) =>
                                                               @testable_prod _ _ q10 q10 :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q4 q5) q11 (plot_proof q11) :); have q15 := (plot_proof (fun (q13 : NSA.Obj.El q1.obj) =>
                                                               q14) :); have q16 := (@Plot.app _ _ _ _ _ _ _ _ q12 (fun (q13 : NSA.Obj.El q1.obj) => q14) q15 :); have q17 := (Plot.app (@legal_shortRead G κ C q1) (@legal_auto _ _ _
                                                               (@Obj.instAllLegal G κ C) V q1) :); have q18 := (Plot.app (Plot.app q17 (ly q1)) (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) S q1) :); have q19 := (@legal_auto _ _ _
                                                               (NSA.instAllLegalEl Time) qi1 q1 :); have q20 := (@legal_auto _ _ _ (NSA.instAllLegalEl Stream) qi2 q1 :); have q21 := (Plot.app q16 (Plot.app (Plot.app
                                                               (Plot.app q18 q19) q20) q3) :); have q22 := (Plot.app (Plot.app q17 (ly q1)) (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) ∅ q1) :); (Plot.app q21 (Plot.app (Plot.app
                                                               (Plot.app q22 q19) q20) q3) :)
                                                             have q25 := @testable_prod _ _ q10 q10
                                                             have q26 := @legal_fun (NSA.Obj.El Flip) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Flip) (fun x =>
                                                               Scale.instLawRWitnessInternalSpaceDyn G) (fun i => d2 (shortRead Y S qi1 qi2 i) (shortRead Y ∅ qi1 qi2 i)) q24
                                                             have q27 := @instHFiniteArr _ _ (instHFiniteHFin rounds) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                                             have q28 := @packet_nonempty (HFin rounds)
                                                             have q29 := @instAirArrOfSmallRoot _ _ instSmallRootTime (@instAirOfSmallRoot _ q8)
                                                             have q30 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif Flip)) (@instTestableOfAir _ q29)
                                                             have q31 := @instModMassMeasure Flip G (HDist.unif Flip)
                                                             have q32 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Flip) ravg (instSummatorRElReval (HDist.measure (HDist.unif Flip))) (fun i => d2 (shortRead Y S qi1 qi2 i)
                                                               (shortRead Y ∅ qi1 qi2 i)) q26
                                                             have q33 := @instSupportSupp Flip (HDist.measure (HDist.unif Flip))
                                                             have q34 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q30 q31 _ q33
                                                             have q35 := @Scale.instIsStrictOrderedRingR G
                                                             exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q32 (@Display.probability _ _ _ _ _ _
                                                               (@instDisplayRElRexpectOfNat _ G _ q30) _ rfl) True.intro q0)); intro
    exact h.pair_from (by (suffices q0 : ∀ (capture : ℕ) (i : Fin capture), i.val ≤ capture from (by
                              set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 _ _
                              have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 rounds q2) => have q16 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i)))
                                (q6 : Rep q4.stage qi1 q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rounds _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                have q8 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin rounds) _ qi1 _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 rounds qi1) _ q8 :);
                                have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval qi1) _ (fun i => (q5 i).val) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                (fixed ℕ) _ rounds _ (fun i => q2 (q4.run i)) q10 (Rep.reidx q3 q4) :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q14 := (fun (q13 : ShelfModel.Sample) => q0 (q2
                                (q4.run q13)) (q5 q13) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q12 q14) :) :); (Transfer.discharge _ _ Time _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
                              exact Transfer.doneClose _ _ q20); rename_i qc2 _ _; clear qc2; intro capture _); omega) _ _ _ _
      (by intro; exact id) (by (suffices q0 : ∀ (capture : ℕ) (S : Finset (Fin capture)) ⦃i : Fin capture⦄, Membership.mem (γ := Finset (Fin capture)) ∅ i → i ∈ S from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 cols q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q2
                                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _
                                     (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q6 :); have q30 := (fun (q8 : Reidx q1)
                                     (q9 : (i : ShelfModel.Sample) → Finset (Fin (q2 (q8.run i)))) (q10 : Rep q8.stage S q9) => have q25 := (fun (q11 : NSA.Obj.El Col) (q12 : Reidx q8.stage) (q13 : (i : ShelfModel.Sample) → Fin (q2 (q8.run
                                     (q12.run i)))) (q14 : Rep q12.stage q11 q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2 (q8.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage)
                                     (Rep.reidx (Rep.reidx q3 q8) q12) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _
                                     (fun i => Fin (q2 (q8.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instEmptyCollectionEl._proof_1 Col) _ q17 :);
                                     have q19 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset Col) _ ∅ _ (fun i => ∅) q17 q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Col _ q11 _ q13 q19 q14 :);
                                     have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset Col) _ S _ (fun i => q9 (q12.run i)) q17
                                     (Rep.reidx q10 q12) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Col _ q11 _ q13 q22 q14 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q23 :);
                                     (Transfer.tr_arrow _ _ _ _ q21 q24 :) :); have q26 := (Transfer.tr_all Col _ (fun ⦃i : NSA.Obj.El Col⦄ => Membership.mem (γ := NSA.Obj.El (HFinset Col)) ∅ i → i ∈ S) (fun
                                     (i : ShelfModel.Sample) ⦃i_1 : Fin (q2 (q8.run i))⦄ => Membership.mem (γ := Finset (Fin (q2 (q8.run i)))) ∅ i_1 → i_1 ∈ q9 i) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                     (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q8))) q25 :); have q28 := (fun (q27 : ShelfModel.Sample) => q0 (q2 (q8.run q27)) (q9 q27) :);
                                     (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q26 q28) :) :); (Transfer.discharge _ _ Mask _ _ q7 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q31 :)
                                   exact Transfer.doneClose _ _ q33); clear S; intro capture S); simp)
  have d : dust r ≤ r := by unfold dust; (set_option backward.isDefEq.respectTransparency false in
                                          let q2 : (Hy ℝ) := hnatCast cols
                                          let q3 := Scale.res G q2
                                          have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                          let q7 := Tropic.Step.one q6
                                          let q9 := Slack 700000000
                                          let q10 := Tropic.Step.zero q6
                                          have q12 := fun (q8 : Tropic.Good q6 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q6 true true q9) (Tropic.Op.ltNot q6 q10 q9) (@And.left _ _ (@Slack_growth _))
                                            (Tropic.Step.of_zero q6 q9 true q8)
                                          have q13 := Tropic.Step.cmp_link q6 (Scale.v root) q9 q7 (@And.right _ _ (@SlackS_cmp _)) q12
                                          let q14 := Scale.R.val q3
                                          let q15 := q2 - q14
                                          let q16 := Tropic.Step.cost q6 (hnatCast Current.base)
                                          let q17 : (Hy ℝ) := hnatCast Current.base ^ 100
                                          let q18 := Tropic.Step.cost q6 (Scale.v root)
                                          have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          let q20 := Scale.R.val r / Scale.R.val (q3 ^ 8)
                                          let q21 := q14 ^ 8
                                          let q22 : (Tropic.Basis q6) := { base := 4841, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q15) fun h => q7) (Tropic.fork q6 2 (fun h => q16)
                                                                             (Tropic.fork q6 3 (fun h => hnatCast Current.base) fun h => q17))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Op.sub q6 q2 q17) fun h => q2)
                                                                             (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 (hnatCast Current.base) q9) (Tropic.fork q6 8 (fun h => q9) fun h => q18)))) (Tropic.fork q6 14 (Tropic.fork q6 11
                                            (Tropic.fork q6 10 (fun h => Scale.v root) fun h => 2) (Tropic.fork q6 12 (fun h => Tropic.Op.sub q6 2 (Scale.v root)) (Tropic.fork q6 13 (fun h => Tropic.Step.cost q6 q9) fun h => q14)))
                                            (Tropic.fork q6 16 (Tropic.fork q6 15 (fun h => Tropic.Op.sub q6 q20 (Scale.R.val r)) fun h => Scale.R.val r) (Tropic.fork q6 17 (fun h => q20) (Tropic.fork q6 18 (fun h => q21) fun h =>
                                            Tropic.Op.inv q6 q21)))) }
                                          have q23 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q22 1 q7 4841 rfl rfl)
                                          have q24 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q23)
                                          have q25 := Tropic.spot_intro q6 q22 3 (hnatCast Current.base) 4841 rfl rfl
                                          let q27 := Tropic.Step.two q6
                                          let q29 := Q 509999999
                                          have q30 := @Iff.mp _ (¬Tropic.Cmp q6 q29 q9 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                          have q31 := Tropic.Mag.ofUnit _ _ q29 _ (Tropic.Mag.negUnit _ _ _ q23)
                                          have q36 := Tropic.Mag.ofUnit _ _ q29 _ q23
                                          have q38 := fun (q28 : Tropic.Cmp q6 q27 (Tropic.Step.cost q6 q9) q7) => have q32 := (Tropic.Mag.plus _ _ _ _ q31 _ (@Tropic.Mag.weak q6 q22 q29 q27 _ _
                                            (@Tropic.spot_intro q6 q22 13 _ 4841 rfl rfl) q7 _ (Tropic.spot_intro q6 q22 1 q7 4841 rfl rfl) q28 (@Tropic.Step.cmp_link q6 q27 q9 _ (@Tropic.Step.cost_lb q6 q9) q12)
                                            (@Tropic.Mag.twoMark q6 q29)) :); have q33 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 q22 13 _ 4841 rfl rfl) _ q32 (@Tropic.checked q6 q22 _ 4841 rfl rfl) :);
                                            have q34 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q22 13 _ 4841 rfl rfl) q33 :); have q35 := (Tropic.Mag.plus _ _ _ _ q34 _ (@Tropic.Mag.weak q6 q22 q29 q27 q9 _
                                            (Tropic.spot_intro q6 q22 8 q9 4841 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 13 _ 4841 rfl rfl) (@Tropic.Step.cost_lb q6 q9) q12 (@Tropic.Mag.twoMark q6 q29)) :);
                                            have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 1 q7 4841 rfl rfl) _ _ (Tropic.spot_intro q6 q22 8 q9 4841 rfl rfl) q30 q13 _ (Tropic.Mag.plus _ _ _ _ q36 _ q35)
                                            (@Tropic.checked q6 q22 _ 4841 rfl rfl) :); (Tropic.Mag.finish _ _ q37 :)
                                          have q39 := Tropic.Mag.ofUnit _ _ q27 _ (Tropic.Mag.negUnit _ _ _ q23)
                                          have q42 := fun (q40 : Tropic.Good q6 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q40)
                                          have q48 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 _ _ (@Tropic.spot_intro q6 q22 7 _ 4841 rfl rfl) q9 _
                                            (Tropic.spot_intro q6 q22 8 q9 4841 rfl rfl) _ _ q25 (@Tropic.Op.subRow q6 _ q9)))
                                          have q49 := Tropic.spot_intro q6 q22 7 (Tropic.Op.sub q6 (hnatCast Current.base) q9) 4841 rfl rfl
                                          have q50 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q9) base_cast)
                                          have q53 := fun (q47 : ¬Tropic.Cmp q6 q27 q9 (hnatCast Current.base)) => have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4841 3)))
                                            (Tropic.Lin.ofSmall _ _ true _ true _ _ q25 q47) (Tropic.Pack.spot (Nat.pow 4841 7)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q49 q50) :);
                                            (Tropic.Lin.finish q6 q22 true q9 true (Tropic.Pack.spot (Nat.pow 4841 8)) (Tropic.spot_intro q6 q22 8 q9 4841 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 4841 7)) (Tropic.Pack.spot (Nat.pow 4841 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4841 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 4841 3))) (Tropic.Pack.spot (Nat.pow 4841 7)))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q51) 0 (@Tropic.checked q6 q22 _ 4841 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q10 q9) (@And.left _ _
                                            (@Slack_growth _))) :)
                                          have q54 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q53) q12
                                          have q55 := Tropic.Mag.weak _ _ _ q27 _ _ q25 _ _ (Tropic.spot_intro q6 q22 2 q16 4841 rfl rfl) (Tropic.Step.cost_lb q6 (hnatCast Current.base)) q54 (Tropic.Mag.rootMark q6 q27)
                                          have q56 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 8 q9 4841 rfl rfl) _ _ q25 (Classical.byContradiction q53) q12 (Tropic.Mag.rootMark q6 q27)
                                          have q62 := fun (q26 : Tropic.Cmp q6 q27 q16 q7) => have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 2 q16 4841 rfl rfl) _ _ (Tropic.spot_intro q6 q22 1 q7 4841 rfl rfl) q26 q42
                                            (Tropic.Mag.rootMark q6 q27) :); have q44 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q22 2 q16 4841 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q39 _ q43)
                                            (@Tropic.checked q6 q22 _ 4841 rfl rfl) :); have q45 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q22 2 q16 4841 rfl rfl) q44 :); have q46 := (Tropic.Mag.plus _ _ _ _
                                            (@Tropic.Mag.weak q6 q22 q27 q27 _ _ (@Tropic.spot_intro q6 q22 13 _ 4841 rfl rfl) q9 _ (Tropic.spot_intro q6 q22 8 q9 4841 rfl rfl) (@Tropic.Step.cost_ub q6 q9 q38)
                                            (@Tropic.Step.cmp_link q6 q27 q9 _ (@Tropic.Step.cost_lb q6 q9) q12) (@Tropic.Mag.rootMark q6 q27)) _ q45 :); have q57 := (Tropic.Mag.plus _ _ _ _ q46 _ (Tropic.Mag.plus _ _ _ _ q55 _ q56) :);
                                            have q58 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 q22 13 _ 4841 rfl rfl) _ q57 (@Tropic.checked q6 q22 _ 4841 rfl rfl) :); have q59 := (Tropic.Mag.marked _ _ _ _ _
                                            (@Tropic.spot_intro q6 q22 13 _ 4841 rfl rfl) q58 :); have q60 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q27 _ q23) _ q59 :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                            (Tropic.spot_intro q6 q22 1 q7 4841 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 13 _ 4841 rfl rfl) q38 q13 _ q60 (@Tropic.checked q6 q22 _ 4841 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :)
                                          have q63 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q6 q22 2 q16 4841 rfl rfl) _ _ q25 (Tropic.Step.cost_ub _ _ q62) q42 (Tropic.Mag.twoMark q6 (Scale.v G))
                                          have q64 := Tropic.spot_intro q6 q22 10 (Scale.v root) 4841 rfl rfl
                                          have q66 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q22 _ (@Tropic.Lin.rscale q6 q22 _ _ (@Tropic.spot_intro q6 q22 11 _ 4841 rfl rfl) q7 _
                                            (Tropic.spot_intro q6 q22 1 q7 4841 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q22 _ _ (@Tropic.spot_intro q6 q22 12 _ 4841 rfl rfl) _ _ q64 _ _
                                            (@Tropic.spot_intro q6 q22 11 _ 4841 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                                          have q67 := Tropic.spot_intro q6 q22 12 (Tropic.Op.sub q6 2 (Scale.v root)) 4841 rfl rfl
                                          have q68 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v root))) (Tropic.Op.leSub q6 2 (Scale.v root)) (Scale.two_le (SlackS 700000000))
                                          have q71 := fun (q65 : ¬Tropic.Promo q6 true q7 (Scale.v root)) => have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4841 10)))
                                            (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q64 q65) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4841 12))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q67 q68) :);
                                            (Tropic.Lin.finish q6 q22 true q7 true (Tropic.Pack.spot (Nat.pow 4841 1)) (Tropic.spot_intro q6 q22 1 q7 4841 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                               (Tropic.Pack.spot (Nat.pow 4841 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4841 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4841 12))
                                               (Tropic.Pack.spot (Nat.pow 4841 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4841 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4841 10))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 4841 12))))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q69) 1 (@Tropic.checked q6 q22 _ 4841 rfl rfl) (Tropic.Step.pos_one q6) :)
                                          have q72 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q71)
                                          have q73 := Tropic.Mag.weak _ _ _ _ _ _ q64 _ _ (Tropic.spot_intro q6 q22 1 q7 4841 rfl rfl) (root_le h) (Tropic.Step.cmp_link _ q27 _ _ q72 q13) (Tropic.Mag.rootMark q6 (Scale.v G))
                                          have q77 := fun (q75 : Tropic.Good q6 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q75)
                                          have q86 := fun (q74 : Tropic.Cmp q6 q27 q18 q7) => have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 9 q18 4841 rfl rfl) _ _ (Tropic.spot_intro q6 q22 1 q7 4841 rfl rfl) q74 q77
                                            (Tropic.Mag.rootMark q6 q27) :); have q79 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q22 9 q18 4841 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q39 _ q78)
                                            (@Tropic.checked q6 q22 _ 4841 rfl rfl) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 8 q9 4841 rfl rfl) _ _ (Tropic.spot_intro q6 q22 1 q7 4841 rfl rfl) (@And.right _ _
                                            (@SlackS_cmp _)) q12 q79 :); have q81 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q22 q27 q27 _ _ (@Tropic.spot_intro q6 q22 13 _ 4841 rfl rfl) q9 _
                                            (Tropic.spot_intro q6 q22 8 q9 4841 rfl rfl) (@Tropic.Step.cost_ub q6 q9 q38) (@Tropic.Step.cmp_link q6 q27 q9 _ (@Tropic.Step.cost_lb q6 q9) q12) (Tropic.Mag.rootMark q6 q27)) _ q80 :);
                                            have q82 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 q22 13 _ 4841 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q39 _ q81) (@Tropic.checked q6 q22 _ 4841 rfl rfl) :);
                                            have q83 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q22 13 _ 4841 rfl rfl) q82 :); have q84 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q27 _ q23) _ q83 :);
                                            have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 1 q7 4841 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 13 _ 4841 rfl rfl) q38 q13 _ q84
                                            (@Tropic.checked q6 q22 _ 4841 rfl rfl) :); (Tropic.Mag.finish _ _ q85 :)
                                          have q87 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q6 q22 9 q18 4841 rfl rfl) _ _ q64 (Tropic.Step.cost_ub _ _ q86) q77 (Tropic.Mag.twoMark q6 (Scale.v G))
                                          have q88 := Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.plus _ _ _ _ q73 _ q87)
                                          have q89 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q22 9 q18 4841 rfl rfl) _ q88 (@Tropic.checked q6 q22 _ 4841 rfl rfl)
                                          have q90 := Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q6 q22 1 q7 4841 rfl rfl) (@And.right _ _ root_cmp) q54 q89
                                          have q91 := Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.plus _ _ _ _ q63 _ q90)
                                          have q92 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 2 _ 4841 rfl rfl) _ q91 (@Tropic.checked q6 q22 _ 4841 rfl rfl)
                                          have q93 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q22 2 q16 4841 rfl rfl) q92
                                          have q94 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q7 4841 rfl rfl))) _ (Tropic.Mag.times _ _ _ _ q93 100)
                                          have q97 := Tropic.spot_intro q6 q22 5 (Tropic.Op.sub q6 q2 q17) 4841 rfl rfl
                                          have q98 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 q17) cols_cast)
                                          have q103 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 _ _ q97 q17 _ (Tropic.spot_intro q6 q22 4 q17 4841 rfl rfl) q2 _
                                            (Tropic.spot_intro q6 q22 6 q2 4841 rfl rfl) (@Tropic.Op.subRow q6 q2 q17)))
                                          have q105 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 q17) cols_cast)
                                          have q109 := fun (q107 : Tropic.Good q6 true true q17) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q53) q12 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q17 99 rfl)
                                            (@Tropic.Step.sign_zero q6 q17 (@Tropic.Step.pow_even q6 _ q17 50 rfl) q107))
                                          have q111 := fun (q102 : ¬Tropic.Cmp q6 q27 q17 q2) => have q104 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q22 6 q2 4841 rfl rfl) q102 :);
                                            have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4841 6))) q104 (Tropic.Pack.spot (Nat.pow 4841 5)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q97 q105) :);
                                            (Tropic.Lin.finish q6 q22 true q17 true (Tropic.Pack.spot (Nat.pow 4841 4)) (Tropic.spot_intro q6 q22 4 q17 4841 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 4841 5)) (Tropic.Pack.spot (Nat.pow 4841 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4841 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 4841 6))) (Tropic.Pack.spot (Nat.pow 4841 5)))) (Tropic.Lin.plus _ _ _ _ _ q103 _ q106) 0 (@Tropic.checked q6 q22 _ 4841 rfl rfl) q109 :)
                                          have q114 := fun (q112 : Tropic.Good q6 false false q17) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q53) q12 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q17 99 rfl) q112)
                                          have q117 := fun (q101 : Tropic.Good q6 true true q2) => have q115 := (Tropic.Step.sign_zero q6 q2 (trop_hnatCast cols) q101 :);
                                            (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q111) q114 q115 :)
                                          have q119 := fun (q95 : ¬Tropic.Cmp q6 q27 q2 q17) => have q96 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q22 4 q17 4841 rfl rfl) q95 :); have q99 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4841 4))) q96 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4841 5))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q97 q98) :);
                                            have q100 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q22 _ q2 _ (@Tropic.Lin.radd q6 q22 _ _ (@Tropic.spot_intro q6 q22 5 _ 4841 rfl rfl) q17 _
                                            (Tropic.spot_intro q6 q22 4 q17 4841 rfl rfl) q2 _ (Tropic.spot_intro q6 q22 6 q2 4841 rfl rfl) (@Tropic.Op.subRow q6 q2 q17))) _ q99 :);
                                            (Tropic.Lin.finish q6 q22 true q2 true (Tropic.Pack.spot (Nat.pow 4841 6)) (Tropic.spot_intro q6 q22 6 q2 4841 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 4841 5)) (Tropic.Pack.spot (Nat.pow 4841 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4841 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4841 4)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4841 5))))) q100 0 (@Tropic.checked q6 q22 _ 4841 rfl rfl) q117 :)
                                          have q120 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q111) q114
                                          have q121 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 6 q2 4841 rfl rfl) _ _ (Tropic.spot_intro q6 q22 4 q17 4841 rfl rfl) (Classical.byContradiction q119) q120 (Tropic.Mag.twoMark q6
                                            (Scale.v G))
                                          have q122 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q22 _ _ (@Tropic.Mag.ofPow q6 q22 _ _ q25 q17 _ (@Tropic.spot_intro q6 q22 4 q17 4841 rfl rfl) 100 rfl q54)) _ q121
                                          have q123 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q22 _ _ (@Tropic.Mag.weak q6 q22 _ q27 _ _ q25 q16 _ (Tropic.spot_intro q6 q22 2 q16 4841 rfl rfl) (Tropic.Step.cost_lb q6
                                            (hnatCast Current.base)) q54 (Tropic.Mag.twoMark q6 (Scale.v G))) 100) _ q122
                                          have q125 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q2 q7) => have q124 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q7 4841 rfl rfl) _ _
                                            (@Tropic.spot_intro q6 _ 6 q2 4841 rfl rfl) q4 q13 _ (Tropic.Mag.plus _ _ _ _ q94 _ q123) (@Tropic.checked q6 q22 _ 4841 rfl rfl) :); (Tropic.Mag.finish _ _ q124 :)
                                          have q126 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q125)
                                          have q127 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q15) (@Iff.refl _) q126
                                          have q129 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q22 0 q15 4841 rfl rfl) _ _ (Tropic.spot_intro q6 q22 14 q14 4841 rfl rfl) _ _ (Tropic.spot_intro q6 q22 6 q2 4841 rfl rfl)
                                            (Tropic.Op.subRow q6 q2 q14)
                                          have q130 := Tropic.Lin.rzPlus _ _ _ q129 _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 _ _ q97 q17 _ (Tropic.spot_intro q6 q22 4 q17 4841 rfl rfl) q2 _
                                            (Tropic.spot_intro q6 q22 6 q2 4841 rfl rfl) (@Tropic.Op.subRow q6 q2 q17)))
                                          have q141 := Tropic.spot_intro q6 q22 16 (Scale.R.val r) 4841 rfl rfl
                                          have q144 := fun (q142 : Tropic.Good q6 false false (Scale.R.val r)) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val r)) (¬Tropic.Good q6 true true (Scale.R.val r))
                                            (Tropic.Op.ltNot q6 q10 (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) (Charge.pos (charge h))) (Tropic.Step.of_zero q6 (Scale.R.val r) true q142)
                                          have q152 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q6 q22 q29 _ (@Tropic.Mag.negUnit q6 q22 _ (@Tropic.Mag.ofPow q6 q22 _ _ q25 q17 _
                                            (Tropic.spot_intro q6 q22 4 q17 4841 rfl rfl) 100 rfl q54))) 8
                                          have q153 := Tropic.Mag.plus _ _ _ _ q152 _ (@Tropic.Mag.times q6 q22 q29 _ (@Tropic.Mag.strong q6 q22 q29 q29 q7 _ (Tropic.spot_intro q6 q22 1 q7 4841 rfl rfl) q9 _
                                            (Tropic.spot_intro q6 q22 8 q9 4841 rfl rfl) q30 q13) 799)
                                          have q155 := Tropic.Lin.ofZero _ _ true (Scale.R.val r) _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 _ _ (@Tropic.spot_intro q6 q22 15 _ 4841 rfl rfl) _ _ q141 q20 _
                                            (Tropic.spot_intro q6 q22 17 q20 4841 rfl rfl) (@Tropic.Op.subRow q6 q20 _)))
                                          have q177 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q6 q22 2 q16 4841 rfl rfl)
                                          have q178 := Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.times _ _ _ _ q177 100)
                                          have q182 := Tropic.checked q6 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4841 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4841 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4841 1))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4841 2)) 100)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 4841 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4841 2)))) 100) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4841 3)) 100)
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4841 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4841 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4841 4)))))))) 4841 rfl rfl
                                          have q184 := fun (q1 : (¬r / q3 ^ 8 ≤ r :)) => have q159 := (fun (q157 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q20 (Scale.R.val r))) => q1 (@Iff.mpr _ _ (@RTrop.le G _ r) (@Iff.mpr _ _
                                            (@Tropic.Op.leSub q6 q20 _) (@Tropic.Step.sign_cover q6 _ q157))) :); have q160 := (Tropic.Lin.ofGood _ _ _ (Scale.R.val r) _ _ _ (@Tropic.spot_intro q6 q22 15 _ 4841 rfl rfl)
                                            (Classical.byContradiction q159) :); have q163 := (fun (q154 : ¬Tropic.Cmp q6 q27 (Scale.R.val r) q20) => have q156 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                            (Tropic.spot_intro q6 q22 17 q20 4841 rfl rfl) q154 :); have q161 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4841 17))) q156 (Tropic.Pack.spot
                                            (Nat.pow 4841 15)) q160 :); (Tropic.Lin.finish q6 q22 true (Scale.R.val r) true (Tropic.Pack.spot (Nat.pow 4841 16)) q141 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 4841 15)) (Tropic.Pack.spot (Nat.pow 4841 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4841 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 4841 17))) (Tropic.Pack.spot (Nat.pow 4841 15)))) (Tropic.Lin.plus _ _ _ _ _ q155 _ q161) 0 (@Tropic.checked q6 q22 _ 4841 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q10 (Scale.R.val r))
                                            (Iff.mp (@RTrop.lt G 0 r) (Charge.pos (charge h)))) :) :); have q164 := (Tropic.Mag.weak _ _ _ _ _ _ q141 _ _ (Tropic.spot_intro q6 q22 17 q20 4841 rfl rfl) (Classical.byContradiction q163) q144
                                            (Tropic.Mag.twoMark q6 q29) :); have q169 := (fun (q131 : Tropic.Promo q6 true q17 q14) => have q132 := (Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.promo_cmp _ _ _ _ q131) q114 :);
                                            have q133 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q22 14 q14 4841 rfl rfl) _ _ (Tropic.spot_intro q6 q22 18 q21 4841 rfl rfl) _ rfl q132 :); have q134 := (Tropic.Mag.ofUnit _ _ q29 _
                                            (Tropic.Mag.negUnit _ _ _ q133) :); have q135 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q36 800) _ q134 :); have q138 := (fun (q136 : Tropic.Good q6 false false q21) =>
                                            Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.promo_cmp _ _ _ _ q131) q114 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q14 q21 7 rfl) q136) :); have q139 := (Tropic.Mag.ofInv _ _ _ _
                                            (Tropic.spot_intro q6 q22 18 q21 4841 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 19 _ 4841 rfl rfl) rfl q138 :); have q140 := (Tropic.Mag.ofUnit _ _ q29 _ (Tropic.Mag.negUnit _ _ _ q139) :);
                                            have q147 := (fun (q145 : Tropic.Good q6 false false (Tropic.Op.inv q6 q21)) => Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.promo_cmp _ _ _ _ q131) q114 (@Iff.mp _ _
                                            (@Tropic.Step.pow_zero_link q6 q14 q21 7 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q21 _ rfl _ _) q145)) :); have q148 := (Tropic.Step.prod_nz q6 (Scale.R.val r) (Tropic.Op.inv q6 q21) q20
                                            (Tropic.Op.divRow q6 (Scale.R.val r) q21) q144 q147 :); have q149 := (Tropic.Mag.ofMul _ _ _ _ q141 _ _ (@Tropic.spot_intro q6 q22 19 _ 4841 rfl rfl) _ _
                                            (Tropic.spot_intro q6 q22 17 q20 4841 rfl rfl) (Tropic.Op.divRow q6 (Scale.R.val r) q21) q148 :); have q150 := (Tropic.Mag.ofUnit _ _ q29 _ q149 :); have q151 := (Tropic.Mag.plus _ _ _ _ q135 _
                                            (Tropic.Mag.plus _ _ _ _ q140 _ q150) :); have q165 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q22 q29 _ (@Tropic.Mag.weak q6 q22 q29 q27 q17 _
                                            (Tropic.spot_intro q6 q22 4 q17 4841 rfl rfl) q14 _ (Tropic.spot_intro q6 q22 14 q14 4841 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q131) q114 (@Tropic.Mag.twoMark q6 q29)) 8) _ q164 :);
                                            have q166 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q22 q29 _ (@Tropic.Mag.weak q6 q22 q29 q27 q9 _ (Tropic.spot_intro q6 q22 8 q9 4841 rfl rfl) _ _ q25 (Classical.byContradiction q53) q12
                                            (@Tropic.Mag.twoMark q6 q29)) 800) _ q165 :); have q167 := (Tropic.Mag.plus _ _ _ _ q151 _ (Tropic.Mag.plus _ _ _ _ q153 _ q166) :); have q168 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                            (Tropic.spot_intro q6 q22 1 q7 4841 rfl rfl) _ _ (Tropic.spot_intro q6 q22 8 q9 4841 rfl rfl) q30 q13 _ q167 (@Tropic.checked q6 q22 _ 4841 rfl rfl) :); (Tropic.Mag.finish _ _ q168 :) :);
                                            have q170 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q22 14 q14 4841 rfl rfl) q169 :); have q171 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q130)
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4841 14))) q170 :); have q175 := (fun (q128 : ¬Tropic.Promo q6 true q17 q15) => have q172 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                            (Tropic.spot_intro q6 q22 0 q15 4841 rfl rfl) q128 :); have q173 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4841 0))) q172 (Tropic.Pack.spot (Nat.pow 4841 5))
                                            (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q97 q105) :); (Tropic.Lin.finish q6 q22 true q17 true (Tropic.Pack.spot (Nat.pow 4841 4)) (Tropic.spot_intro q6 q22 4 q17 4841 rfl rfl) (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4841 0)) (Tropic.Pack.spot (Nat.pow 4841 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 4841 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4841 5)) (Tropic.Pack.spot (Nat.pow 4841 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 4841 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4841 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4841 0))) (Tropic.Pack.spot (Nat.pow 4841 5))))
                                            (Tropic.Lin.plus _ _ _ _ _ q171 _ q173) 0 (@Tropic.checked q6 q22 _ 4841 rfl rfl) q109 :) :); have q176 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q175) :);
                                            have q179 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q6 q22 4 q17 4841 rfl rfl) _ _ (Tropic.spot_intro q6 q22 0 q15 4841 rfl rfl) q176 q114 (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                                            have q180 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q22 _ _ (@Tropic.Mag.negUnit q6 q22 _ (@Tropic.Mag.ofPow q6 q22 _ _ q25 q17 _
                                            (Tropic.spot_intro q6 q22 4 q17 4841 rfl rfl) 100 rfl q54))) _ q179 :); have q181 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q22 _ _ q63 100) _ q180 :);
                                            have q183 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q15 4841 rfl rfl) _ _ (Tropic.spot_intro q6 q22 1 q7 4841 rfl rfl) q127 (Tropic.Step.cmp_link _ q27 _ _ q176 q114) _
                                            (Tropic.Mag.plus _ _ _ _ q178 _ q181) q182 :); (Tropic.Mag.finish _ _ q183 :)
                                          exact Classical.byContradiction q184)
  have n : 0 ≤ cap G S := by unfold cap; (set_option backward.isDefEq.respectTransparency false in
                                          let q2 : (Hy ℝ) := hnatCast (HFinset.card S)
                                          let q3 := Scale.res G q2
                                          have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                          let q7 := Slack 700000000
                                          let q8 := Tropic.Step.zero q6
                                          have q10 := fun (q4 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 q8 q7) (@And.left _ _ (@Slack_growth _))
                                            (Tropic.Step.of_zero q6 q7 true q4)
                                          let q11 := Tropic.Step.one q6
                                          have q12 := Tropic.Step.cmp_link q6 (Scale.v root) q7 q11 (@And.right _ _ (@SlackS_cmp _)) q10
                                          let q13 := Tropic.Step.cost q6 (Scale.v root)
                                          let q14 := Q 509999999
                                          let q15 := Scale.R.val q3
                                          let q16 := q2 - q15
                                          let q17 : (Hy ℝ) := hnatCast Current.base
                                          let q18 := Tropic.Step.cost q6 q17
                                          let q19 := q17 ^ 100
                                          let q20 : (Hy ℝ) := hnatCast cols
                                          let q21 : (Tropic.Basis q6) := { base := 409, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q13) (Tropic.fork q6 1 (fun h => q11) fun h => Scale.v root)) (Tropic.fork q6 3
                                                                             (fun h => q14) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q14) fun h => q7))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q16) (Tropic.fork q6 7 (fun h =>
                                            q15) fun h => q18)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q17) fun h => q2) (Tropic.fork q6 11 (fun h => q19) fun h => q20))) }
                                          have q22 := Tropic.spot_intro q6 q21 4 (Tropic.Step.cost q6 q14) 409 rfl rfl
                                          let q23 := Tropic.Step.two q6
                                          let q24 := Tropic.Mag.join q6 q23 q14
                                          have q25 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 q24 (Scale.v G))
                                          have q26 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q25)
                                          have q29 := fun (q27 : Tropic.Good q6 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q6 true true q14) (Tropic.Op.ltNot q6 q8 q14) (@And.left _ _ (@Q_large _))
                                            (Tropic.Step.of_zero q6 q14 true q27)
                                          have q30 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q6 q21 3 q14 409 rfl rfl) _ _ q22 (Tropic.Step.cost_lb q6 q14) q29 (@Tropic.Mag.leftMark q6 _ q23 q14 (Tropic.Mag.leftMark _ _ _ _ q25))
                                          have q31 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q22 q26) _ q30
                                          have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q11 409 rfl rfl))) _ q31
                                          have q33 := @Iff.mp _ (¬Tropic.Cmp q6 q23 q14 q11) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                          have q34 := Tropic.checked q6 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 409 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 409 3))))))) 409 rfl rfl
                                          have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 1 q11 409 rfl rfl) _ _ (Tropic.spot_intro q6 q21 3 q14 409 rfl rfl) q33 q12 _ q32 q34
                                          have q36 := @Iff.mp _ (¬Tropic.Cmp q6 q14 q7 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                          have q37 := Tropic.spot_intro q6 q21 2 (Scale.v root) 409 rfl rfl
                                          have q39 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q21 1 q11 409 rfl rfl)
                                          have q40 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q24)
                                          have q41 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q22 q40) _ (@Tropic.Mag.weak q6 q21 q24 q23 q14 _ (Tropic.spot_intro q6 q21 3 q14 409 rfl rfl) _ _ q22
                                            (Tropic.Step.cost_lb q6 q14) q29 (@Tropic.Mag.leftMark q6 q24 q23 q14 (Tropic.Mag.rootMark q6 q24)))
                                          have q42 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q24 _ q39) _ q41
                                          have q43 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 1 q11 409 rfl rfl) _ _ (Tropic.spot_intro q6 q21 3 q14 409 rfl rfl) q33 q12 _ q42 q34
                                          have q44 := Tropic.Mag.ofUnit _ _ q24 _ (Tropic.Mag.negUnit _ _ _ q39)
                                          have q47 := fun (q45 : Tropic.Good q6 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q45)
                                          have q48 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q24)
                                          have q54 := fun (q38 : Tropic.Cmp q6 q23 q13 q11) => have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q21 0 q13 409 rfl rfl) _ _
                                            (Tropic.spot_intro q6 q21 1 q11 409 rfl rfl) q38 q47 q48 :); have q50 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q21 0 q13 409 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q44 _ q49)
                                            (@Tropic.checked q6 q21 _ 409 rfl rfl) :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q21 5 q7 409 rfl rfl) _ _ (Tropic.spot_intro q6 q21 1 q11 409 rfl rfl) (@And.right _ _
                                            (@SlackS_cmp _)) q10 q50 :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 1 q11 409 rfl rfl) _ _ (Tropic.spot_intro q6 q21 5 q7 409 rfl rfl) q36 q12 _ q51
                                            (@Tropic.checked q6 q21 _ 409 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q43 q52) :)
                                          have q55 := Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.cost_ub _ _ q54) q47
                                          have q56 := Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ (Tropic.spot_intro q6 q21 1 q11 409 rfl rfl) (root_le h) q55 (@Tropic.Mag.rightMark q6 _ q24 _ q25)
                                          have q57 := Tropic.Mag.plus _ _ _ _ q56 _ (@Tropic.Mag.weak q6 q21 _ q23 q13 _ (Tropic.spot_intro q6 q21 0 q13 409 rfl rfl) _ _ q37 (Tropic.Step.cost_ub _ _ q54) q47
                                            (@Tropic.Mag.leftMark q6 _ q23 q14 (Tropic.Mag.leftMark _ _ _ _ q25)))
                                          have q58 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q21 _ _ (@Tropic.Mag.negUnit q6 q21 _ (@Tropic.Mag.ofOne q6 q21 _ (Tropic.spot_intro q6 q21 1 q11 409 rfl rfl)))) _ q57
                                          have q59 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q21 0 q13 409 rfl rfl) _ q58 (@Tropic.checked q6 q21 _ 409 rfl rfl)
                                          have q60 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q21 5 q7 409 rfl rfl) _ _ (Tropic.spot_intro q6 q21 1 q11 409 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q10 q59
                                          have q61 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 1 q11 409 rfl rfl) _ _ (Tropic.spot_intro q6 q21 5 q7 409 rfl rfl) q36 q12 _ q60 (@Tropic.checked q6 q21 _ 409 rfl rfl)
                                          have q64 := Tropic.Mag.weak q6 q21 q24 q23 q13 (Tropic.Pack.spot (Nat.pow 409 0)) (Tropic.spot_intro q6 q21 0 q13 409 rfl rfl) (Scale.v root) (Tropic.Pack.spot (Nat.pow 409 2)) q37
                                            (Tropic.Step.cost_ub _ _ q54) q47 q48
                                          have q67 := fun (q65 : Tropic.Good q6 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q65)
                                          have q76 := fun (q63 : Tropic.Cmp q6 q23 q18 q11) => have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q21 8 q18 409 rfl rfl) _ _
                                            (Tropic.spot_intro q6 q21 1 q11 409 rfl rfl) q63 q67 q48 :); have q69 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q21 8 q18 409 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q44 _ q68)
                                            (@Tropic.checked q6 q21 _ 409 rfl rfl) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ (Tropic.spot_intro q6 q21 1 q11 409 rfl rfl) (@And.left _ _ root_cmp) q55 q69 :);
                                            have q71 := (Tropic.Mag.plus q6 q21 q24 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 0)))) q64 (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 409 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 2)))) q70 :); have q72 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q21 0 q13 409 rfl rfl) _
                                            (Tropic.Mag.plus _ _ _ _ q44 _ q71) (@Tropic.checked q6 q21 _ 409 rfl rfl) :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q21 5 q7 409 rfl rfl) _ _
                                            (Tropic.spot_intro q6 q21 1 q11 409 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q10 q72 :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 1 q11 409 rfl rfl) _ _
                                            (Tropic.spot_intro q6 q21 5 q7 409 rfl rfl) q36 q12 _ q73 (@Tropic.checked q6 q21 _ 409 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q43 q74) :)
                                          have q77 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q25)
                                          have q78 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q6 q21 8 q18 409 rfl rfl) _ _ (Tropic.spot_intro q6 q21 9 q17 409 rfl rfl) (Tropic.Step.cost_ub _ _ q76) q67 q77
                                          have q79 := Tropic.Mag.plus _ _ _ _ q78 _ (@Tropic.Mag.weak q6 q21 _ _ q17 _ (Tropic.spot_intro q6 q21 9 q17 409 rfl rfl) q11 _ (Tropic.spot_intro q6 q21 1 q11 409 rfl rfl) (@And.right _ _ root_cmp)
                                            (@Tropic.Step.cmp_link q6 q23 q18 q17 (Tropic.Step.cost_ub _ _ q76) q67) q59)
                                          have q80 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q21 _ _ (Tropic.Mag.negUnit _ _ _ q39)) _ q79
                                          have q81 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q21 8 q18 409 rfl rfl) _ q80 (@Tropic.checked q6 q21 _ 409 rfl rfl)
                                          have q82 := Tropic.Mag.marked q6 q21 (Tropic.Mag.join q6 q24 (Scale.v G)) q17 (Tropic.Pack.spot (Nat.pow 409 8)) (Tropic.spot_intro q6 q21 8 q18 409 rfl rfl) q81
                                          have q83 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q82 100) _ (@Tropic.Mag.times q6 q21 _ _ (@Tropic.Mag.weak q6 q21 _ q23 q17 _ (Tropic.spot_intro q6 q21 9 q17 409 rfl rfl) q18 _
                                            (Tropic.spot_intro q6 q21 8 q18 409 rfl rfl) (@Tropic.Step.cost_lb q6 q17) (@Tropic.Step.cmp_link q6 q23 q18 q17 (Tropic.Step.cost_ub _ _ q76) q67) q77) 100)
                                          have q84 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q21 _ _ q39) _ q83
                                          let q86 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q20 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                          have q87 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          let q88 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                          let q89 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q88
                                          have q90 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q89
                                          have q91 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q87 q90
                                          have q92 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q2 q20) (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.atom q6 q20) q91
                                          have q93 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q2 q20)) (Tropic.Op.leSub q6 q2 q20) (mask_cols S)
                                          have q94 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q95 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
                                          have q96 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q87 q94 q95
                                          have q97 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q92 q93) q96
                                          have q98 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q100 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q88)
                                          have q101 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q87 q100
                                          have q103 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q88 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q109 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                          have q110 := @Cash.Proof.preB _ (Tropic.X.NF.setup q6) q17 _ _ _ 1 1 q109
                                          have q111 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q110 rfl
                                          let q112 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
                                          have q113 := Tropic.X.NF.powDouble _ q112 1 _ _ (@Tropic.X.NF.powFirst q6 _) q111
                                          have q114 := @Cash.Proof.preB _ (Tropic.X.NF.setup q6) q17 _ _ _ 2 1 q109
                                          have q115 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q114 rfl
                                          have q116 := Tropic.X.NF.powStep q6 q112 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 2 (@Cash.Proof.eps (Hy ℝ)
                                            (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 3 (@Cash.Proof.eps (Hy ℝ)
                                            (Tropic.X.NF.setup q6)))) q113 q115
                                          have q117 := @Cash.Proof.preB _ (Tropic.X.NF.setup q6) q17 _ _ _ 3 3 q109
                                          have q118 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q117 rfl
                                          have q119 := @Cash.Proof.preB _ (Tropic.X.NF.setup q6) q17 _ _ _ 6 6 q109
                                          have q120 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q119 rfl
                                          have q121 := Tropic.X.NF.powDouble _ q112 6 _ _ (Tropic.X.NF.powDouble _ q112 3 _ _ q116 q118) q120
                                          have q122 := @Cash.Proof.preB _ (Tropic.X.NF.setup q6) q17 _ _ _ 12 12 q109
                                          have q123 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q122 rfl
                                          have q124 := @Cash.Proof.preB _ (Tropic.X.NF.setup q6) q17 _ _ _ 24 1 q109
                                          have q125 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q124 rfl
                                          let q126 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 24 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
                                          let q127 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 25 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
                                          have q128 := Tropic.X.NF.powStep q6 q112 24 q126 q127 (Tropic.X.NF.powDouble _ q112 12 _ _ q121 q123) q125
                                          have q129 := @Cash.Proof.preB _ (Tropic.X.NF.setup q6) q17 _ _ _ 25 25 q109
                                          have q130 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q129 rfl
                                          have q131 := @Cash.Proof.preB _ (Tropic.X.NF.setup q6) q17 _ _ _ 50 50 q109
                                          have q132 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q131 rfl
                                          have q133 := Tropic.X.NF.powDouble _ q112 50 _ _ (Tropic.X.NF.powDouble _ q112 25 _ _ q128 q130) q132
                                          let q134 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 100 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                          let q135 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q134
                                          have q136 := Tropic.X.NF.powEnd q6 q17 q19 100 q112 q135 rfl (Tropic.X.NF.atom q6 q17) q133
                                          have q138 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q134 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q139 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q134 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q140 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q86)
                                          have q141 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q139 q140
                                          have q142 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q20 q19) (Tropic.X.NF.atom q6 q20) q136 q141
                                          have q143 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q20 q19) cols_cast)
                                          have q144 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q139 q98 q95
                                          have q145 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q20 _ _ _ q142 q143) q144
                                          have q146 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q86)
                                          have q147 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q139 q146
                                          have q158 := fun (q62 : ¬Tropic.Cmp q6 (Scale.v G) q2 q11) => have q106 := (fun (q85 : ¬Tropic.Cmp q6 q23 q2 q20) => have q99 := (Tropic.X.D.small q6 true q2 true q20 (@Cash.Proof.leaf (Hy ℝ)
                                            (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q86) (Tropic.X.NF.atom q6 q20) q85 :); have q102 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q99 q98) q97 q101 :);
                                            have q104 := (Tropic.X.D.doneNeg _ _ _ _ _ q102 (Tropic.X.NF.atom q6 q2) q103 :); have q105 := (Tropic.Step.sign_zero q6 q2 (Cash.NSARules.nat_nonneg (HFinset.card S)) q104 :);
                                            (Tropic.Step.cmp_z _ _ _ _ q62 q105 :) :); have q107 := (Tropic.Mag.weak q6 q21 (Tropic.Mag.join q6 q24 (Scale.v G)) q23 q2 (Tropic.Pack.spot (Nat.pow 409 10))
                                            (Tropic.spot_intro q6 q21 10 q2 409 rfl rfl) q20 (Tropic.Pack.spot (Nat.pow 409 12)) (Tropic.spot_intro q6 q21 12 q20 409 rfl rfl) (Classical.byContradiction q106)
                                            (Tropic.Step.cmp_z _ _ _ _ q62) q77 :); have q152 := (fun (q108 : ¬Tropic.Cmp q6 q23 q20 q19) => have q137 := (Tropic.X.D.small q6 true q20 true q19 q135 q136 q108 :);
                                            have q148 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q137 q138) q145 q147 :); have q149 := (Tropic.X.D.doneNeg _ _ _ _ _ q148 (Tropic.X.NF.atom q6 q20) q87 :);
                                            have q150 := (Tropic.Step.sign_zero q6 q20 (Cash.NSARules.nat_nonneg cols) q149 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) (Tropic.Step.cmp_z _ _ _ _ q62) q150 :) :);
                                            have q153 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) (Tropic.Step.cmp_z _ _ _ _ q62) :); have q154 := (Tropic.Mag.weak _ _ _ _ _ _
                                            (Tropic.spot_intro q6 q21 12 q20 409 rfl rfl) _ _ (Tropic.spot_intro q6 q21 11 q19 409 rfl rfl) (Classical.byContradiction q152) q153 q77 :); have q155 := (Tropic.Mag.plus _ _ _ _
                                            (@Tropic.Mag.ofUnit q6 q21 _ _ (@Tropic.Mag.ofPow q6 q21 q17 _ (Tropic.spot_intro q6 q21 9 q17 409 rfl rfl) q19 _ (@Tropic.spot_intro q6 q21 11 q19 409 rfl rfl) 100 rfl
                                            (@Tropic.Step.cmp_link q6 q23 q18 q17 (Tropic.Step.cost_ub _ _ q76) q67))) _ (Tropic.Mag.plus _ _ _ _ q107 _ q154) :); have q156 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                            (Tropic.spot_intro q6 q21 1 q11 409 rfl rfl) _ _ (Tropic.spot_intro q6 q21 10 q2 409 rfl rfl) q62 q12 _ (Tropic.Mag.plus _ _ _ _ q84 _ q155) (@Tropic.checked q6 q21 _ 409 rfl rfl) :);
                                            have q157 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q35 q61) q156 :); (Tropic.Mag.finish _ _ q157 :)
                                          have q159 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q158)
                                          have q160 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q11 q16) (@Iff.refl _) q159
                                          have q162 := Tropic.X.D.good q6 true q15 false q2 q89 (Tropic.X.NF.atom q6 q2) (Cash.NSARules.nat_nonneg (HFinset.card S))
                                          let q163 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                          have q164 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q163 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q165 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q164 q90
                                          have q166 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q2 q15) (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.atom q6 q15) q165
                                          have q168 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q164 q94 q95
                                          have q169 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q163)
                                          have q170 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q94 q169
                                          have q182 := fun (q1 : ¬0 ≤ q3) => have q174 := (fun (q161 : ¬Tropic.Promo q6 true q15 q16) => have q167 := (Tropic.X.D.lack q6 q15 true q16 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6)
                                            (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q163) q89) q166 q161 :); have q171 := (Tropic.X.D.plus _ _ _ _ _ _ q162 (Tropic.X.D.negate _ _ _ _ _ q167 q168) q170 :);
                                            have q172 := (Tropic.X.D.donePos _ _ _ _ q171 (Tropic.X.NF.atom q6 q15) :); have q173 := (@Iff.mpr _ (Tropic.Good q6 true false q15) (@RTrop.le G 0 q3) q172 :); (q1 q173 :) :);
                                            have q175 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q174) :); have q178 := (fun (q176 : Tropic.Good q6 false false q15) => have q177 := (@Iff.mpr _
                                            (Tropic.Good q6 true false q15) (@RTrop.le G 0 q3) (Tropic.Step.of_zero q6 q15 false q176) :); (q1 q177 :) :); have q179 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q21 _ _ q11 _
                                            (Tropic.spot_intro q6 q21 1 q11 409 rfl rfl) q15 _ (@Tropic.spot_intro q6 q21 7 q15 409 rfl rfl) (@Tropic.X.G.lower q6 _ q15 (@XRTrop.val G q3) rfl q178) q12
                                            (@Tropic.Mag.rightMark q6 _ q24 _ q25)) _ (@Tropic.Mag.weak q6 q21 _ q23 q15 _ (@Tropic.spot_intro q6 q21 7 q15 409 rfl rfl) q16 _ (Tropic.spot_intro q6 q21 6 q16 409 rfl rfl) q175 q178 q77) :);
                                            have q180 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 6 q16 409 rfl rfl) _ _ (Tropic.spot_intro q6 q21 1 q11 409 rfl rfl) q160 (Tropic.Step.cmp_link _ q23 _ _ q175 q178) _ q179
                                            (@Tropic.checked q6 q21 _ 409 rfl rfl) :); have q181 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q35 q61) q180 :); (Tropic.Mag.finish _ _ q181 :)
                                          exact Classical.byContradiction q182)
  linarith only [(abs_le.mp (print_pair p S ∅)).2,v,d,h.charge.pos,
    mul_nonneg n h.charge.pos.le]

set_option maxHeartbeats 4000000 in
theorem print_gate {S} (s : S ⊆ deck) (c) (m : Focus (f c) S) :
    cost (Z S) (align (f c)) / W.dim ≤ mist r := by
  have ly : Legal Y := h.legal
  refine le_trans (b := dust r + 2*dust r) ?_
    (by unfold dust mist; (set_option backward.isDefEq.respectTransparency false in
                           let q2 : (Hy ℝ) := hnatCast cols
                           let q3 := Scale.res G q2
                           let q4 := r / q3 ^ 8
                           have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           let q6 := 2 * q4
                           let q7 := q4 + q6
                           let q8 : (Hy ℝ) := hnatCast Current.base
                           let q9 := Scale.res G q8
                           let q10 := r / q9 ^ 37
                           have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q13 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q12 }
                           let q14 := Tropic.Step.one q13
                           let q16 := Slack 700000000
                           let q17 := Tropic.Step.zero q13
                           have q19 := fun (q15 : Tropic.Good q13 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q13 true true q16) (Tropic.Op.ltNot q13 q17 q16) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q13 q16 true q15)
                           have q20 := Tropic.Step.cmp_link q13 (Scale.v root) q16 q14 (@And.right _ _ (@SlackS_cmp _)) q19
                           let q21 := Scale.R.val q3
                           let q22 := q2 - q21
                           let q23 := Tropic.Step.cost q13 q8
                           let q24 := q8 ^ 100
                           let q25 := Tropic.Step.cost q13 (Scale.v root)
                           let q26 := Scale.R.val r / Scale.R.val (q3 ^ 8)
                           let q27 := Scale.R.val r / Scale.R.val (q9 ^ 37)
                           let q28 := Tropic.Op.sub q13 (Scale.R.val q4 + Scale.R.val q6) q27
                           let q29 := q21 ^ 8
                           let q30 := Scale.R.val q9
                           let q31 := q8 - q30
                           let q32 := q30 ^ 37
                           let q33 := Tropic.Op.inv q13 q32
                           let q34 := @Tropic.Basis.mk q13 6299 (@Tropic.fork q13 12 (Tropic.fork q13 5 (Tropic.fork q13 2 (Tropic.fork q13 0 (fun h => q22) (Tropic.fork q13 1 (fun h => q14) fun h => q23)) (Tropic.fork q13 3 (fun h => q8)
                             (Tropic.fork q13 4 (fun h => q24) fun h => q2))) (Tropic.fork q13 8 (Tropic.fork q13 6 (fun h => Tropic.Op.sub q13 q2 q24) (Tropic.fork q13 7 (fun h => Tropic.Op.sub q13 q8 q16) fun h => q16))
                             (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => q25) fun h => Scale.v root) (Tropic.fork q13 11 (fun h => 2) fun h => Tropic.Op.sub q13 2 (Scale.v root))))) (@Tropic.fork q13 19 (@Tropic.fork q13 15
                             (@Tropic.fork q13 13 (fun h => Tropic.Step.cost q13 q16) (@Tropic.fork q13 14 (fun h => q21) (fun (x47 : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2)
                             (Scale.R.val q4)))) (Tropic.fork q13 17 (Tropic.fork q13 16 (fun h => q26) fun h => Scale.R.val q4 + Scale.R.val q6) (Tropic.fork q13 18 (fun h => q28) fun h => q27))) (Tropic.fork q13 22 (Tropic.fork q13 20
                             (fun h => q29) (Tropic.fork q13 21 (fun h => Tropic.Op.inv q13 q29) fun h => Scale.R.val r)) (Tropic.fork q13 24 (Tropic.fork q13 23 (fun h => q31) fun h => q30) (Tropic.fork q13 25 (fun h => q32) fun h =>
                             q33)))))
                           have q35 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q13 q34 1 q14 6299 rfl rfl)
                           have q36 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q35)
                           let q38 := Tropic.Step.two q13
                           let q41 := Q 509999999
                           have q42 := @Iff.mp _ (¬Tropic.Cmp q13 q41 q16 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                           have q43 := Tropic.Mag.ofUnit _ _ q41 _ (Tropic.Mag.negUnit _ _ _ q35)
                           have q48 := Tropic.Mag.ofUnit _ _ q41 _ q35
                           have q50 := fun (q40 : Tropic.Cmp q13 q38 (Tropic.Step.cost q13 q16) q14) => have q44 := (Tropic.Mag.plus _ _ _ _ q43 _ (@Tropic.Mag.weak q13 q34 q41 q38 _ _ (@Tropic.spot_intro q13 q34 13 _ 6299 rfl rfl) q14 _
                             (Tropic.spot_intro q13 q34 1 q14 6299 rfl rfl) q40 (@Tropic.Step.cmp_link q13 q38 q16 _ (@Tropic.Step.cost_lb q13 q16) q19) (@Tropic.Mag.twoMark q13 q41)) :); have q45 := (Tropic.Mag.forceMark _ _ _ _ _
                             (@Tropic.spot_intro q13 q34 13 _ 6299 rfl rfl) _ q44 (@Tropic.checked q13 q34 _ 6299 rfl rfl) :); have q46 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q13 q34 13 _ 6299 rfl rfl) q45 :);
                             have q47 := (Tropic.Mag.plus _ _ _ _ q46 _ (@Tropic.Mag.weak q13 q34 q41 q38 q16 _ (Tropic.spot_intro q13 q34 8 q16 6299 rfl rfl) _ _ (@Tropic.spot_intro q13 q34 13 _ 6299 rfl rfl)
                             (@Tropic.Step.cost_lb q13 q16) q19 (@Tropic.Mag.twoMark q13 q41)) :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q34 1 q14 6299 rfl rfl) _ _
                             (Tropic.spot_intro q13 q34 8 q16 6299 rfl rfl) q42 q20 _ (Tropic.Mag.plus _ _ _ _ q48 _ q47) (@Tropic.checked q13 q34 _ 6299 rfl rfl) :); (Tropic.Mag.finish _ _ q49 :)
                           have q51 := Tropic.Mag.ofUnit _ _ q38 _ (Tropic.Mag.negUnit _ _ _ q35)
                           have q54 := fun (q52 : Tropic.Good q13 false false q25) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q52)
                           have q63 := fun (q39 : Tropic.Cmp q13 q38 q25 q14) => have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q34 9 q25 6299 rfl rfl) _ _ (Tropic.spot_intro q13 q34 1 q14 6299 rfl rfl) q39 q54
                             (Tropic.Mag.rootMark q13 q38) :); have q56 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q13 q34 9 q25 6299 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q51 _ q55) (@Tropic.checked q13 q34 _ 6299 rfl rfl) :);
                             have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q34 8 q16 6299 rfl rfl) _ _ (Tropic.spot_intro q13 q34 1 q14 6299 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q19 q56 :);
                             have q58 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q13 q34 q38 q38 _ _ (@Tropic.spot_intro q13 q34 13 _ 6299 rfl rfl) q16 _ (Tropic.spot_intro q13 q34 8 q16 6299 rfl rfl) (@Tropic.Step.cost_ub q13 q16 q50)
                             (@Tropic.Step.cmp_link q13 q38 q16 _ (@Tropic.Step.cost_lb q13 q16) q19) (@Tropic.Mag.rootMark q13 q38)) _ q57 :); have q59 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q13 q34 13 _ 6299 rfl rfl) _
                             (Tropic.Mag.plus _ _ _ _ q51 _ q58) (@Tropic.checked q13 q34 _ 6299 rfl rfl) :); have q60 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q13 q34 13 _ 6299 rfl rfl) q59 :);
                             have q61 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q35) _ q60 :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q34 1 q14 6299 rfl rfl) _ _
                             (@Tropic.spot_intro q13 q34 13 _ 6299 rfl rfl) q50 q20 _ q61 (@Tropic.checked q13 q34 _ 6299 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :)
                           have q64 := Tropic.spot_intro q13 q34 10 (Scale.v root) 6299 rfl rfl
                           have q65 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q13 q34 9 q25 6299 rfl rfl) _ _ q64 (Tropic.Step.cost_ub _ _ q63) q54 (Tropic.Mag.rootMark q13 q38)
                           have q67 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzPlus q13 q34 _ (@Tropic.Lin.rscale q13 q34 _ _ (@Tropic.spot_intro q13 q34 11 _ 6299 rfl rfl) q14 _ (Tropic.spot_intro q13 q34 1 q14 6299 rfl rfl) 1 2
                             (@Tropic.Op.castRow q13 2)) _ (@Tropic.Lin.radd q13 q34 _ _ (@Tropic.spot_intro q13 q34 12 _ 6299 rfl rfl) _ _ q64 _ _ (@Tropic.spot_intro q13 q34 11 _ 6299 rfl rfl) (@Tropic.Op.subRow q13 _ _)))
                           have q68 := Tropic.spot_intro q13 q34 12 (Tropic.Op.sub q13 2 (Scale.v root)) 6299 rfl rfl
                           have q69 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 2 (Scale.v root))) (Tropic.Op.leSub q13 2 (Scale.v root)) (Scale.two_le (SlackS 700000000))
                           have q72 := fun (q66 : ¬Tropic.Promo q13 true q14 (Scale.v root)) => have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 10))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q64 q66)
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 12))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q68 q69) :);
                             (Tropic.Lin.finish q13 q34 true q14 true (Tropic.Pack.spot (Nat.pow 6299 1)) (Tropic.spot_intro q13 q34 1 q14 6299 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                (Tropic.Pack.spot (Nat.pow 6299 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6299 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 12)) (Tropic.Pack.spot
                                (Nat.pow 6299 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 6299 12))))) (Tropic.Lin.plus _ _ _ _ _ q67 _ q70) 1 (@Tropic.checked q13 q34 _ 6299 rfl rfl) (Tropic.Step.pos_one q13) :)
                           have q73 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q72)
                           have q76 := fun (q74 : Tropic.Good q13 false false q23) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q74)
                           have q85 := fun (q37 : Tropic.Cmp q13 q38 q23 q14) => have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q34 2 q23 6299 rfl rfl) _ _ (Tropic.spot_intro q13 q34 1 q14 6299 rfl rfl) q37 q76
                             (Tropic.Mag.rootMark q13 q38) :); have q78 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q13 q34 2 q23 6299 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q51 _ q77) (@Tropic.checked q13 q34 _ 6299 rfl rfl) :);
                             have q79 := (Tropic.Mag.weak _ _ _ _ _ _ q64 _ _ (Tropic.spot_intro q13 q34 1 q14 6299 rfl rfl) (@And.left _ _ root_cmp) (Tropic.Step.cmp_link _ q38 _ _ q73 q20) q78 :);
                             have q80 := (Tropic.Mag.plus _ _ _ _ q51 _ (Tropic.Mag.plus _ _ _ _ q65 _ q79) :); have q81 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q13 q34 9 q25 6299 rfl rfl) _ q80
                             (@Tropic.checked q13 q34 _ 6299 rfl rfl) :); have q82 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q13 q34 9 q25 6299 rfl rfl) q81 :); have q83 := (Tropic.Mag.plus _ _ _ _
                             (Tropic.Mag.ofUnit _ _ q38 _ q35) _ q82 :); have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q34 1 q14 6299 rfl rfl) _ _ (Tropic.spot_intro q13 q34 9 q25 6299 rfl rfl) q63 q20 _ q83
                             (@Tropic.checked q13 q34 _ 6299 rfl rfl) :); (Tropic.Mag.finish _ _ q84 :)
                           have q86 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q13 q34 2 q23 6299 rfl rfl) _ _ (Tropic.spot_intro q13 q34 3 q8 6299 rfl rfl) (Tropic.Step.cost_ub _ _ q85) q76 (Tropic.Mag.twoMark q13 (Scale.v G))
                           have q88 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzNeg q13 q34 _ (@Tropic.Lin.radd q13 q34 _ _ (@Tropic.spot_intro q13 q34 7 _ 6299 rfl rfl) q16 _ (Tropic.spot_intro q13 q34 8 q16 6299 rfl rfl) q8 _
                             (Tropic.spot_intro q13 q34 3 q8 6299 rfl rfl) (@Tropic.Op.subRow q13 q8 q16)))
                           have q90 := Tropic.spot_intro q13 q34 7 (Tropic.Op.sub q13 q8 q16) 6299 rfl rfl
                           have q91 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q13 q8 q16) base_cast)
                           have q94 := fun (q87 : ¬Tropic.Cmp q13 q38 q16 q8) => have q89 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q13 q34 3 q8 6299 rfl rfl) q87 :); have q92 := (Tropic.Lin.plus _ _ _ _
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 3))) q89 (Tropic.Pack.spot (Nat.pow 6299 7)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q90 q91) :);
                             (Tropic.Lin.finish q13 q34 true q16 true (Tropic.Pack.spot (Nat.pow 6299 8)) (Tropic.spot_intro q13 q34 8 q16 6299 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 6299 7)) (Tropic.Pack.spot (Nat.pow 6299 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 3)))
                                (Tropic.Pack.spot (Nat.pow 6299 7)))) (Tropic.Lin.plus _ _ _ _ _ q88 _ q92) 0 (@Tropic.checked q13 q34 _ 6299 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q13 q17 q16) (@And.left _ _ (@Slack_growth _))) :)
                           have q95 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q94) q19
                           have q96 := Tropic.Mag.plus _ _ _ _ q36 _ (@Tropic.Mag.plus q13 q34 _ _ (@Tropic.Mag.weak q13 q34 _ _ _ _ q64 q14 _ (Tropic.spot_intro q13 q34 1 q14 6299 rfl rfl) (@root_le G κ C V f X r Y h)
                             (Tropic.Step.cmp_link _ q38 _ _ q73 q20) (@Tropic.Mag.rootMark q13 _)) _ (@Tropic.Mag.weak q13 q34 _ q38 q25 _ (Tropic.spot_intro q13 q34 9 q25 6299 rfl rfl) _ _ q64 (Tropic.Step.cost_ub _ _ q63) q54
                             (Tropic.Mag.twoMark q13 (Scale.v G))))
                           have q97 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q13 q34 9 q25 6299 rfl rfl) _ q96 (@Tropic.checked q13 q34 _ 6299 rfl rfl)
                           have q98 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q34 3 q8 6299 rfl rfl) _ _ (Tropic.spot_intro q13 q34 1 q14 6299 rfl rfl) (@And.right _ _ root_cmp) q95 q97
                           have q99 := Tropic.Mag.plus _ _ _ _ q36 _ (Tropic.Mag.plus _ _ _ _ q86 _ q98)
                           have q100 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q13 _ 2 _ 6299 rfl rfl) _ q99 (@Tropic.checked q13 q34 _ 6299 rfl rfl)
                           have q101 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q13 q34 2 q23 6299 rfl rfl) q100
                           have q102 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ _ _ (@Tropic.Mag.ofOne q13 _ _ (@Tropic.spot_intro q13 _ 1 q14 6299 rfl rfl))) _ (Tropic.Mag.times _ _ _ _ q101 100)
                           have q105 := Tropic.spot_intro q13 q34 6 (Tropic.Op.sub q13 q2 q24) 6299 rfl rfl
                           have q106 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q13 q2 q24) cols_cast)
                           have q111 := Tropic.Lin.ofZero _ _ true q24 _ (@Tropic.Lin.rzNeg q13 q34 _ (@Tropic.Lin.radd q13 q34 _ _ q105 q24 _ (Tropic.spot_intro q13 q34 4 q24 6299 rfl rfl) q2 _ (Tropic.spot_intro q13 q34 5 q2 6299 rfl rfl)
                             (@Tropic.Op.subRow q13 q2 q24)))
                           have q113 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q13 q2 q24) cols_cast)
                           have q117 := fun (q115 : Tropic.Good q13 true true q24) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q94) q19 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q13 q8 q24 99 rfl)
                             (@Tropic.Step.sign_zero q13 q24 (@Tropic.Step.pow_even q13 q8 q24 50 rfl) q115))
                           have q119 := fun (q110 : ¬Tropic.Cmp q13 q38 q24 q2) => have q112 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q13 q34 5 q2 6299 rfl rfl) q110 :); have q114 := (Tropic.Lin.plus _ _ _ _
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 5))) q112 (Tropic.Pack.spot (Nat.pow 6299 6)) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q105 q113) :);
                             (Tropic.Lin.finish q13 q34 true q24 true (Tropic.Pack.spot (Nat.pow 6299 4)) (Tropic.spot_intro q13 q34 4 q24 6299 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 6299 6)) (Tropic.Pack.spot (Nat.pow 6299 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 5)))
                                (Tropic.Pack.spot (Nat.pow 6299 6)))) (Tropic.Lin.plus _ _ _ _ _ q111 _ q114) 0 (@Tropic.checked q13 q34 _ 6299 rfl rfl) q117 :)
                           have q122 := fun (q120 : Tropic.Good q13 false false q24) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q94) q19 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q13 q8 q24 99 rfl) q120)
                           have q125 := fun (q109 : Tropic.Good q13 true true q2) => have q123 := (Tropic.Step.sign_zero q13 q2 (trop_hnatCast cols) q109 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q119) q122 q123 :)
                           have q127 := fun (q103 : ¬Tropic.Cmp q13 q38 q2 q24) => have q104 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q13 q34 4 q24 6299 rfl rfl) q103 :); have q107 := (Tropic.Lin.plus _ _ _ _
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 4))) q104 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 6))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q105 q106) :); have q108 := (Tropic.Lin.plus _ _ _ _ _
                             (@Tropic.Lin.ofZero q13 q34 _ q2 _ (@Tropic.Lin.radd q13 q34 _ _ (@Tropic.spot_intro q13 q34 6 _ 6299 rfl rfl) q24 _ (Tropic.spot_intro q13 q34 4 q24 6299 rfl rfl) q2 _
                             (Tropic.spot_intro q13 q34 5 q2 6299 rfl rfl) (@Tropic.Op.subRow q13 q2 q24))) _ q107 :);
                             (Tropic.Lin.finish q13 q34 true q2 true (Tropic.Pack.spot (Nat.pow 6299 5)) (Tropic.spot_intro q13 q34 5 q2 6299 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 6))
                                (Tropic.Pack.spot (Nat.pow 6299 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 6299 6))))) q108 0 (@Tropic.checked q13 q34 _ 6299 rfl rfl) q125 :)
                           have q128 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q119) q122
                           have q129 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q34 5 q2 6299 rfl rfl) _ _ (Tropic.spot_intro q13 q34 4 q24 6299 rfl rfl) (Classical.byContradiction q127) q128 (Tropic.Mag.twoMark q13 (Scale.v G))
                           have q130 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q34 _ _ (@Tropic.Mag.ofPow q13 q34 q8 _ (Tropic.spot_intro q13 q34 3 q8 6299 rfl rfl) q24 _
                             (@Tropic.spot_intro q13 q34 4 q24 6299 rfl rfl) 100 rfl q95)) _ q129
                           have q131 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 q34 _ _ (@Tropic.Mag.weak q13 q34 _ q38 q8 _ (Tropic.spot_intro q13 q34 3 q8 6299 rfl rfl) q23 _ (Tropic.spot_intro q13 q34 2 q23 6299 rfl rfl)
                             (@Tropic.Step.cost_lb q13 q8) q95 (Tropic.Mag.twoMark q13 (Scale.v G))) 100) _ q130
                           have q133 := fun (q11 : ¬Tropic.Cmp q13 (Scale.v G) q2 q14) => have q132 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q13 _ 1 q14 6299 rfl rfl) _ _ (@Tropic.spot_intro q13 _ 5 q2 6299 rfl rfl) q11 q20 _
                             (Tropic.Mag.plus _ _ _ _ q102 _ q131) (@Tropic.checked q13 q34 _ 6299 rfl rfl) :); (Tropic.Mag.finish _ _ q132 :)
                           have q134 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q133)
                           have q135 := @Iff.mp _ (¬Tropic.Cmp q13 (Scale.v G) q14 q22) (@Iff.refl _) q134
                           have q141 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q13 q34 23 q31 6299 rfl rfl) _ _ (Tropic.spot_intro q13 q34 24 q30 6299 rfl rfl) _ _ (Tropic.spot_intro q13 q34 3 q8 6299 rfl rfl)
                             (Tropic.Op.subRow q13 q8 q30)
                           have q142 := Tropic.Lin.rzPlus _ _ _ q141 _ (@Tropic.Lin.rzNeg q13 q34 _ (@Tropic.Lin.radd q13 q34 _ _ q90 q16 _ (Tropic.spot_intro q13 q34 8 q16 6299 rfl rfl) q8 _ (Tropic.spot_intro q13 q34 3 q8 6299 rfl rfl)
                             (@Tropic.Op.subRow q13 q8 q16)))
                           have q145 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q35) 8
                           have q154 := Tropic.spot_intro q13 q34 22 (Scale.R.val r) 6299 rfl rfl
                           have q158 := fun (q155 : Tropic.Good q13 false false (Scale.R.val r)) => have q156 := (Tropic.Step.of_zero q13 (Scale.R.val r) true q155 :);
                             (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val r)) (¬Tropic.Good q13 true true (Scale.R.val r)) (Tropic.Op.ltNot q13 q17 (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) (Charge.pos
                                (charge h))) q156 :)
                           let q168 := Scale.R.val q7
                           let q169 := Scale.R.val q10
                           have q177 := Tropic.Mag.weak _ _ _ _ _ _ q154 _ _ (Tropic.spot_intro q13 q34 1 q14 6299 rfl rfl) (@Scale.R.mod G r) q158 (Tropic.Mag.rootMark q13 (Scale.v G))
                           have q179 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q13 q34 _ _ (@Tropic.spot_intro q13 q34 15 _ 6299 rfl rfl) q26 _ (Tropic.spot_intro q13 q34 16 q26 6299 rfl rfl) 1 2 (@Tropic.Op.scaleMul q13 _ q26 _ 1 2 rfl
                             (@Tropic.Op.castRow q13 2)))
                           have q180 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 q34 q26 _ (Tropic.spot_intro q13 q34 16 q26 6299 rfl rfl) _ _ (@Tropic.spot_intro q13 q34 15 _ 6299 rfl rfl) _ _
                             (@Tropic.spot_intro q13 q34 17 _ 6299 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg q13 q34 _ (@Tropic.Lin.radd q13 q34 q28 _ (Tropic.spot_intro q13 q34 18 q28 6299 rfl rfl) q27 _
                             (@Tropic.spot_intro q13 q34 19 q27 6299 rfl rfl) _ _ (@Tropic.spot_intro q13 q34 17 _ 6299 rfl rfl) (@Tropic.Op.subRow q13 _ q27)))
                           have q181 := Tropic.Lin.ofZero _ _ true q28 _ (Tropic.Lin.rzPlus _ _ _ q179 _ q180)
                           have q186 := fun (q184 : ¬Tropic.Good q13 true false (Scale.R.val r)) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val r)) (¬Tropic.Good q13 true true (Scale.R.val r))
                             (Tropic.Op.ltNot q13 q17 (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) (Charge.pos (charge h))) (Tropic.Step.sign_cover _ _ q184)
                           have q210 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q13 q34 0 q22 6299 rfl rfl) _ _ (Tropic.spot_intro q13 q34 14 q21 6299 rfl rfl) _ _ (Tropic.spot_intro q13 q34 5 q2 6299 rfl rfl)
                             (Tropic.Op.subRow q13 q2 q21)
                           have q211 := Tropic.Lin.rzPlus _ _ _ q210 _ (@Tropic.Lin.rzNeg q13 q34 _ (@Tropic.Lin.radd q13 q34 _ _ q105 q24 _ (Tropic.spot_intro q13 q34 4 q24 6299 rfl rfl) q2 _ (Tropic.spot_intro q13 q34 5 q2 6299 rfl rfl)
                             (@Tropic.Op.subRow q13 q2 q24)))
                           have q229 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q13 q34 q41 _ (@Tropic.Mag.negUnit q13 q34 _ (@Tropic.Mag.ofPow q13 q34 q8 _ (Tropic.spot_intro q13 q34 3 q8 6299 rfl rfl) q24 _
                             (Tropic.spot_intro q13 q34 4 q24 6299 rfl rfl) 100 rfl q95))) 8
                           have q230 := Tropic.Mag.plus _ _ _ _ q229 _ (@Tropic.Mag.times q13 q34 q41 _ (@Tropic.Mag.strong q13 q34 q41 q41 q14 _ (Tropic.spot_intro q13 q34 1 q14 6299 rfl rfl) q16 _
                             (Tropic.spot_intro q13 q34 8 q16 6299 rfl rfl) q42 q20) 762)
                           have q235 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q13 q34 _ (@Tropic.Mag.ofPow q13 q34 q8 _ (Tropic.spot_intro q13 q34 3 q8 6299 rfl rfl) q24 _
                             (Tropic.spot_intro q13 q34 4 q24 6299 rfl rfl) 100 rfl q95))
                           have q238 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q35) 800
                           have q287 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q13 q34 2 q23 6299 rfl rfl)
                           have q288 := Tropic.Mag.plus _ _ _ _ q36 _ (Tropic.Mag.times _ _ _ _ q287 100)
                           have q299 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (@Tropic.spot_intro q13 q34 13 _ 6299 rfl rfl)
                           have q307 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q35) 799
                           have q308 := Tropic.spot_intro q13 q34 20 q29 6299 rfl rfl
                           have q309 := Tropic.spot_intro q13 q34 1 q14 6299 rfl rfl
                           have q310 := @Scale.R.mod G (q3 ^ 8)
                           have q311 := Tropic.Mag.rootMark q13 (Scale.v G)
                           have q325 := Tropic.checked q13 q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6299 2)) 100) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 3))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 2)))) 100))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6299 3)) 100) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 6299 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 6299 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 5)))))))) 6299 rfl rfl
                           have q327 := fun (q1 : ¬q7 ≤ q10) => have q172 := (fun (q167 : q168 = q169) => have q170 := (@Iff.mp (q168 = q169) (Tropic.Good q13 false false q28) (@Tropic.Op.eqSub q13 _ q27) q167 :); have q171 := (@Iff.mpr
                             (q168 ≤ q169) (Tropic.Good q13 true true q28) (@Tropic.Op.leSub q13 _ q27) (Tropic.Step.of_zero _ _ true q170) :); (q1 (Iff.mpr (@RTrop.le G q7 q10) q171) :) :); have q173 := (Tropic.Op.impApp _ _
                             (@Scale.R.gap G q7 q10) (Iff.mpr (@Iff.refl _) q172) :); have q175 := (fun (q166 : ¬Tropic.Cmp q13 (Scale.v G) q14 q28) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q168 - q169)) (@Iff.refl _) q173 (@Iff.mpr _ _
                             (@Iff.refl _) q166) :); have q176 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q34 1 q14 6299 rfl rfl) _ _ (Tropic.spot_intro q13 q34 18 q28 6299 rfl rfl) (Classical.byContradiction q175) q20
                             (Tropic.Mag.rootMark q13 (Scale.v G)) :); have q195 := (fun (q193 : Tropic.Good q13 true true q28) => q1 (@Iff.mpr _ _ (@RTrop.le G q7 q10) (@Iff.mpr _ _ (@Tropic.Op.leSub q13 _ q27) q193)) :); have q200 := (fun
                             (q198 : Tropic.Good q13 false false q28) => have q199 := (@Iff.mpr (q168 ≤ q169) (Tropic.Good q13 true true q28) (@Tropic.Op.leSub q13 _ q27) (Tropic.Step.of_zero _ _ true q198) :); (q1 (Iff.mpr
                             (@RTrop.le G q7 q10) q199) :) :); have q253 := (fun (q251 : ¬Tropic.Good q13 true false q28) => q1 (@Iff.mpr _ _ (@RTrop.le G q7 q10) (@Iff.mpr _ _ (@Tropic.Op.leSub q13 _ q27)
                             (@Tropic.Step.sign_cover q13 q28 q251))) :); have q254 := (Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q13 q34 18 q28 6299 rfl rfl) (Classical.byContradiction q253) :); have q316 := (fun
                             (q137 : Tropic.Promo q13 true q2 q21) => have q146 := (Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.promo_cmp _ _ _ _ q137) q128 :); have q147 := (Tropic.Mag.ofPow _ _ _ _
                             (Tropic.spot_intro q13 q34 14 q21 6299 rfl rfl) _ _ (Tropic.spot_intro q13 q34 20 q29 6299 rfl rfl) _ rfl q146 :); have q148 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q147) :);
                             have q151 := (fun (q149 : Tropic.Good q13 false false q29) => Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.promo_cmp _ _ _ _ q137) q128 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q13 q21 q29 7 rfl) q149) :);
                             have q152 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q13 q34 20 q29 6299 rfl rfl) _ _ (@Tropic.spot_intro q13 q34 21 _ 6299 rfl rfl) rfl q151 :); have q153 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _
                             (Tropic.Mag.negUnit _ _ _ q152) :); have q161 := (fun (q159 : Tropic.Good q13 false false (Tropic.Op.inv q13 q29)) => Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.promo_cmp _ _ _ _ q137) q128 (@Iff.mp _ _
                             (@Tropic.Step.pow_zero_link q13 q21 q29 7 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q13 q29 _ rfl _ _) q159)) :); have q162 := (Tropic.Step.prod_nz q13 (Scale.R.val r) (Tropic.Op.inv q13 q29) q26
                             (Tropic.Op.divRow q13 (Scale.R.val r) q29) q158 q161 :); have q163 := (Tropic.Mag.ofMul _ _ _ _ q154 _ _ (@Tropic.spot_intro q13 q34 21 _ 6299 rfl rfl) _ _ (Tropic.spot_intro q13 q34 16 q26 6299 rfl rfl)
                             (Tropic.Op.divRow q13 (Scale.R.val r) q29) q162 :); have q164 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q163 :); have q165 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q145 _ q148) _
                             (Tropic.Mag.plus _ _ _ _ q153 _ q164) :); have q239 := (Tropic.Mag.plus _ _ _ _ q153 _ (@Tropic.Mag.plus q13 q34 _ _ q164 _ q176) :); have q240 := (Tropic.Mag.plus _ _ _ _
                             (Tropic.Mag.plus _ _ _ _ q238 _ q148) _ q239 :); have q291 := (fun (q143 : Tropic.Promo q13 true q16 q30) => have q189 := (fun (q187 : ¬Tropic.Good q13 true false q33) => Tropic.Step.promo_sign _ _ _ _ q143
                             (@Iff.mp _ _ (@Tropic.Step.pow_odd q13 q30 q32 18 rfl _) (@Iff.mp _ _ (@Tropic.Step.inv_good q13 q32 q33 rfl _ _) (@Tropic.Step.sign_cover q13 q33 q187))) :); have q190 := (Tropic.Step.prod_sign q13
                             (Scale.R.val r) q33 q27 (Tropic.Op.divRow q13 (Scale.R.val r) q32) false false (Classical.byContradiction q186) (Classical.byContradiction q189) :); have q191 := (Tropic.Lin.ofGood _ _ _ q28 false _ _
                             (Tropic.spot_intro q13 q34 19 q27 6299 rfl rfl) q190 :); have q197 := (fun (q178 : ¬Tropic.Cmp q13 q38 q28 q26) => have q182 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                             (Tropic.spot_intro q13 q34 16 q26 6299 rfl rfl) q178 :); have q183 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 16))) q182 3 :); have q192 := (Tropic.Lin.plus _ _ _ _ _ q183
                             (Tropic.Pack.spot (Nat.pow 6299 19)) q191 :); (Tropic.Lin.finish q13 q34 true q28 true (Tropic.Pack.spot (Nat.pow 6299 18)) (Tropic.spot_intro q13 q34 18 q28 6299 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6299 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6299 16)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 16)) (Tropic.Pack.spot (Nat.pow 6299 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 6299 18)) (Tropic.Pack.spot (Nat.pow 6299 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 17))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 6299 16))) 3) (Tropic.Pack.spot (Nat.pow 6299 19)))) (Tropic.Lin.plus _ _ _ _ _ q181 _ q192) 0 (@Tropic.checked q13 q34 _ 6299 rfl rfl) q195 :) :); have q201 := (Tropic.Mag.weak _ _ _ _ _ _
                             (Tropic.spot_intro q13 q34 18 q28 6299 rfl rfl) _ _ (Tropic.spot_intro q13 q34 16 q26 6299 rfl rfl) (Classical.byContradiction q197) q200 (Tropic.Mag.twoMark q13 (Scale.v G)) :);
                             have q202 := (Tropic.Mag.plus _ _ _ _ q201 _ (@Tropic.Mag.times q13 q34 _ _ (@Tropic.Mag.weak q13 q34 _ q38 q2 _ (Tropic.spot_intro q13 q34 5 q2 6299 rfl rfl) q21 _
                             (Tropic.spot_intro q13 q34 14 q21 6299 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q137) q128 (Tropic.Mag.twoMark q13 (Scale.v G))) 8) :); have q206 := (fun (q144 : ¬Tropic.Cmp q13 (Scale.v G) q2 q14) =>
                             have q203 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 q34 _ _ (@Tropic.Mag.strong q13 q34 _ _ q14 _ (Tropic.spot_intro q13 q34 1 q14 6299 rfl rfl) q2 _
                             (Tropic.spot_intro q13 q34 5 q2 6299 rfl rfl) q144 q20) 7) _ q202 :); have q204 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q176 _ q177) _ q203 :); have q205 := (Tropic.Mag.forceOut _ _ _ _ _ _
                             (Tropic.spot_intro q13 q34 1 q14 6299 rfl rfl) _ _ (Tropic.spot_intro q13 q34 5 q2 6299 rfl rfl) q144 q20 _ (Tropic.Mag.plus _ _ _ _ q165 _ q204) (@Tropic.checked q13 q34 _ 6299 rfl rfl) :);
                             (Tropic.Mag.finish _ _ q205 :) :); have q207 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q206) :); have q208 := (@Iff.mp _ (¬Tropic.Cmp q13 (Scale.v G) q14 q22)
                             (@Iff.refl _) q207 :); have q213 := (Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.promo_cmp _ _ _ _ q143) q19 :); have q214 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q13 q34 24 q30 6299 rfl rfl) _ _
                             (Tropic.spot_intro q13 q34 25 q32 6299 rfl rfl) _ rfl q213 :); have q217 := (fun (q215 : Tropic.Good q13 false false q32) => Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.promo_cmp _ _ _ _ q143) q19 (@Iff.mp _ _
                             (@Tropic.Step.pow_zero_link q13 q30 q32 36 rfl) q215) :); have q218 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q13 q34 25 q32 6299 rfl rfl) _ _ (Tropic.spot_intro q13 q34 26 q33 6299 rfl rfl) rfl q217 :);
                             have q219 := (Tropic.Mag.ofUnit _ _ q41 _ q214 :); have q220 := (Tropic.Mag.ofUnit _ _ q41 _ q218 :); have q221 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q34 q41 _ q163) _
                             (Tropic.Mag.plus _ _ _ _ q219 _ q220) :); have q222 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 q34 q41 _ (@Tropic.Mag.times q13 q34 q41 _ q48 763) _ (@Tropic.Mag.plus q13 q34 q41 _
                             (@Tropic.Mag.ofUnit q13 q34 q41 _ (Tropic.Mag.negUnit _ _ _ q147)) _ (@Tropic.Mag.ofUnit q13 q34 q41 _ (Tropic.Mag.negUnit _ _ _ q152)))) _ q221 :); have q225 := (fun (q223 : Tropic.Good q13 false false q33) =>
                             Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.promo_cmp _ _ _ _ q143) q19 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q13 q30 q32 36 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q13 q32 q33 rfl _ _) q223)) :);
                             have q226 := (Tropic.Step.prod_nz q13 (Scale.R.val r) q33 q27 (Tropic.Op.divRow q13 (Scale.R.val r) q32) q158 q225 :); have q227 := (Tropic.Mag.ofMul _ _ _ _ q154 _ _
                             (Tropic.spot_intro q13 q34 26 q33 6299 rfl rfl) _ _ (Tropic.spot_intro q13 q34 19 q27 6299 rfl rfl) (Tropic.Op.divRow q13 (Scale.R.val r) q32) q226 :); have q228 := (Tropic.Mag.ofUnit _ _ q41 _
                             (Tropic.Mag.negUnit _ _ _ q227) :); have q242 := (fun (q234 : ¬Tropic.Cmp q13 (Scale.v G) q8 q14) => have q236 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 q34 _ _ (@Tropic.Mag.strong q13 q34 _ _ q14 _
                             (Tropic.spot_intro q13 q34 1 q14 6299 rfl rfl) q8 _ (Tropic.spot_intro q13 q34 3 q8 6299 rfl rfl) q234 q20) 799) _ (Tropic.Mag.times _ _ _ _ q235 8) :); have q237 := (Tropic.Mag.plus _ _ _ _
                             (Tropic.Mag.plus _ _ _ _ q177 _ q236) _ (@Tropic.Mag.plus q13 q34 _ _ (@Tropic.Mag.times q13 q34 _ _ (@Tropic.Mag.weak q13 q34 _ q38 q24 _ (Tropic.spot_intro q13 q34 4 q24 6299 rfl rfl) q2 _
                             (Tropic.spot_intro q13 q34 5 q2 6299 rfl rfl) (Classical.byContradiction q119) q122 (Tropic.Mag.twoMark q13 (Scale.v G))) 8) _ q202) :); have q241 := (Tropic.Mag.forceOut _ _ _ _ _ _
                             (Tropic.spot_intro q13 q34 1 q14 6299 rfl rfl) _ _ (Tropic.spot_intro q13 q34 3 q8 6299 rfl rfl) q234 q20 _ (Tropic.Mag.plus _ _ _ _ q240 _ q237) (@Tropic.checked q13 q34 _ 6299 rfl rfl) :);
                             (Tropic.Mag.finish _ _ q241 :) :); have q243 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q8) (Classical.byContradiction q242) :); have q244 := (@Iff.mp _ (¬Tropic.Cmp q13 (Scale.v G) q14 q31)
                             (@Iff.refl _) q243 :); have q246 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 q34 _ _ (@Tropic.Mag.times q13 q34 _ _ q36 37) _ (@Tropic.Mag.plus q13 q34 _ _ q148 _ q153)) _ (@Tropic.Mag.plus q13 q34 _ _
                             (@Tropic.Mag.plus q13 q34 _ _ q164 _ (@Tropic.Mag.ofUnit q13 q34 _ _ q214)) _ (@Tropic.Mag.plus q13 q34 _ _ (@Tropic.Mag.ofUnit q13 q34 _ _ q218) _ (@Tropic.Mag.ofUnit q13 q34 _ _
                             (Tropic.Mag.negUnit _ _ _ q227)))) :); have q259 := (fun (q257 : Tropic.Good q13 true true q27) => Tropic.Step.prod_nz q13 (Scale.R.val r) q33 q27 (Tropic.Op.divRow q13 (Scale.R.val r) q32) q158 q225
                             (Tropic.Step.sign_zero _ _ q190 q257) :); have q261 := (fun (q248 : ¬Tropic.Cmp q13 q38 q27 q26) => have q249 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q13 q34 16 q26 6299 rfl rfl) q248 :);
                             have q250 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 16))) q249 3 :); have q255 := (Tropic.Lin.plus _ _ _ _ _ q250 (Tropic.Pack.spot (Nat.pow 6299 18)) q254 :);
                             have q256 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q34 _ q27 _ (Tropic.Lin.rzPlus _ _ _ q179 _ q180)) _ q255 :); (Tropic.Lin.finish q13 q34 true q27 true (Tropic.Pack.spot (Nat.pow 6299 19))
                             (Tropic.spot_intro q13 q34 19 q27 6299 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6299 15)) 1) (Tropic.Pack.swap
                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6299 16)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 16)) (Tropic.Pack.spot (Nat.pow 6299 15))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 6299 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 18)) (Tropic.Pack.spot (Nat.pow 6299 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 6299 17))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 16))) 3) (Tropic.Pack.spot (Nat.pow 6299 18)))) q256 0
                             (@Tropic.checked q13 q34 _ 6299 rfl rfl) q259 :) :); have q262 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q34 19 q27 6299 rfl rfl) _ _ (Tropic.spot_intro q13 q34 16 q26 6299 rfl rfl)
                             (Classical.byContradiction q261) q226 (Tropic.Mag.twoMark q13 (Scale.v G)) :); have q263 := (Tropic.Mag.plus _ _ _ _ q262 _ (@Tropic.Mag.times q13 q34 _ _ (@Tropic.Mag.weak q13 q34 _ q38 q2 _
                             (Tropic.spot_intro q13 q34 5 q2 6299 rfl rfl) q21 _ (Tropic.spot_intro q13 q34 14 q21 6299 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q137) q128 (Tropic.Mag.twoMark q13 (Scale.v G))) 8) :); have q267 := (fun
                             (q233 : Tropic.Promo q13 false q30 q31) => have q245 := (Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.promo_cmp _ _ _ _ q233) q213 :); have q247 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 q34 _ _
                             (@Tropic.Mag.times q13 q34 _ _ (@Tropic.Mag.strong q13 q34 _ _ q31 _ (Tropic.spot_intro q13 q34 23 q31 6299 rfl rfl) q14 _ (Tropic.spot_intro q13 q34 1 q14 6299 rfl rfl) q244 q245) 36) _
                             (@Tropic.Mag.times q13 q34 _ _ (@Tropic.Mag.scaleLB q13 q34 _ q8 _ (Tropic.spot_intro q13 q34 2 q23 6299 rfl rfl)) 800)) _ (@Tropic.Mag.plus q13 q34 _ _ (@Tropic.Mag.times q13 q34 _ _ q86 800) _
                             (Tropic.Mag.times _ _ _ _ q235 8)) :); have q264 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 q34 _ _ (@Tropic.Mag.times q13 q34 _ _ (@Tropic.Mag.weak q13 q34 _ q38 q30 _
                             (Tropic.spot_intro q13 q34 24 q30 6299 rfl rfl) q31 _ (Tropic.spot_intro q13 q34 23 q31 6299 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q233) q213 (Tropic.Mag.twoMark q13 (Scale.v G))) 37) _
                             (@Tropic.Mag.times q13 q34 _ _ (@Tropic.Mag.weak q13 q34 _ q38 q24 _ (Tropic.spot_intro q13 q34 4 q24 6299 rfl rfl) q2 _ (Tropic.spot_intro q13 q34 5 q2 6299 rfl rfl) (Classical.byContradiction q119) q122
                             (Tropic.Mag.twoMark q13 (Scale.v G))) 8)) _ q263 :); have q265 := (Tropic.Mag.plus _ _ _ _ q246 _ (Tropic.Mag.plus _ _ _ _ q247 _ q264) :); have q266 := (Tropic.Mag.forceOut _ _ _ _ _ _
                             (Tropic.spot_intro q13 q34 23 q31 6299 rfl rfl) _ _ (Tropic.spot_intro q13 q34 1 q14 6299 rfl rfl) q244 q245 _ q265 (@Tropic.checked q13 q34 _ 6299 rfl rfl) :); (Tropic.Mag.finish _ _ q266 :) :);
                             have q268 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q34 23 q31 6299 rfl rfl) q267 :); have q272 := (fun (q231 : ¬Tropic.Cmp q13 q38 q30 q8) =>
                             have q232 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q13 q34 3 q8 6299 rfl rfl) q231 :); have q269 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 3))) q232
                             (Tropic.Pack.spot (Nat.pow 6299 23)) q268 :); have q270 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q34 _ q30 _ (@Tropic.Lin.rzNeg q13 q34 _ q141)) _ q269 :); (Tropic.Lin.finish q13 q34 true q30 true
                             (Tropic.Pack.spot (Nat.pow 6299 24)) (Tropic.spot_intro q13 q34 24 q30 6299 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 23)) (Tropic.Pack.spot
                             (Nat.pow 6299 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 3))) (Tropic.Pack.spot (Nat.pow 6299 23)))) q270 0
                             (@Tropic.checked q13 q34 _ 6299 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q143) :) :); have q273 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q34 24 q30 6299 rfl rfl) _ _
                             (Tropic.spot_intro q13 q34 3 q8 6299 rfl rfl) (Classical.byContradiction q272) q213 (Tropic.Mag.twoMark q13 q41) :); have q274 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 q34 q41 _
                             (@Tropic.Mag.weak q13 q34 q41 q38 q16 _ (Tropic.spot_intro q13 q34 8 q16 6299 rfl rfl) q30 _ (Tropic.spot_intro q13 q34 24 q30 6299 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q143) q19
                             (@Tropic.Mag.twoMark q13 q41)) 763) _ (Tropic.Mag.times _ _ _ _ q273 800) :); have q275 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q34 19 q27 6299 rfl rfl) _ _
                             (Tropic.spot_intro q13 q34 16 q26 6299 rfl rfl) (Classical.byContradiction q261) q226 (Tropic.Mag.twoMark q13 q41) :); have q279 := (fun (q212 : Tropic.Promo q13 true q24 q21) =>
                             have q276 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 q34 q41 _ (@Tropic.Mag.weak q13 q34 q41 q38 q24 _ (Tropic.spot_intro q13 q34 4 q24 6299 rfl rfl) q21 _ (Tropic.spot_intro q13 q34 14 q21 6299 rfl rfl)
                             (@Tropic.Step.promo_cmp q13 q24 q21 _ q212) q122 (Tropic.Mag.twoMark q13 q41)) 8) _ q275 :); have q277 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q228 _ q230) _
                             (Tropic.Mag.plus _ _ _ _ q274 _ q276) :); have q278 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q34 1 q14 6299 rfl rfl) _ _ (Tropic.spot_intro q13 q34 8 q16 6299 rfl rfl) q42 q20 _
                             (Tropic.Mag.plus _ _ _ _ q222 _ q277) (@Tropic.checked q13 q34 _ 6299 rfl rfl) :); (Tropic.Mag.finish _ _ q278 :) :); have q280 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                             (Tropic.spot_intro q13 q34 14 q21 6299 rfl rfl) q279 :); have q281 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q211) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 14))) q280 :);
                             have q285 := (fun (q209 : ¬Tropic.Promo q13 true q24 q22) => have q282 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q34 0 q22 6299 rfl rfl) q209 :); have q283 := (Tropic.Lin.plus _ _ _ _
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 0))) q282 (Tropic.Pack.spot (Nat.pow 6299 6)) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q105 q113) :); (Tropic.Lin.finish q13 q34 true q24 true (Tropic.Pack.spot
                             (Nat.pow 6299 4)) (Tropic.spot_intro q13 q34 4 q24 6299 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 0)) (Tropic.Pack.spot
                             (Nat.pow 6299 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 6)) (Tropic.Pack.spot (Nat.pow 6299 4)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 0))) (Tropic.Pack.spot
                             (Nat.pow 6299 6)))) (Tropic.Lin.plus _ _ _ _ _ q281 _ q283) 0 (@Tropic.checked q13 q34 _ 6299 rfl rfl) q117 :) :); have q286 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q285) :);
                             have q289 := (Tropic.Mag.plus _ _ _ _ q288 _ (@Tropic.Mag.plus q13 q34 _ _ (@Tropic.Mag.times q13 q34 _ _ q86 100) _ (@Tropic.Mag.plus q13 q34 _ _ q235 _ (@Tropic.Mag.weak q13 q34 _ q38 q24 _
                             (Tropic.spot_intro q13 q34 4 q24 6299 rfl rfl) q22 _ (Tropic.spot_intro q13 q34 0 q22 6299 rfl rfl) q286 q122 (Tropic.Mag.twoMark q13 (Scale.v G))))) :); have q290 := (Tropic.Mag.forceOut _ _ _ _ _ _
                             (Tropic.spot_intro q13 q34 0 q22 6299 rfl rfl) _ _ (Tropic.spot_intro q13 q34 1 q14 6299 rfl rfl) q208 (Tropic.Step.cmp_link _ q38 _ _ q286 q122) _ q289 (@Tropic.checked q13 q34 _ 6299 rfl rfl) :);
                             (Tropic.Mag.finish _ _ q290 :) :); have q292 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q34 24 q30 6299 rfl rfl) q291 :); have q293 := (Tropic.Lin.plus _ _ _ _ _
                             (Tropic.Lin.ofZero _ _ true q16 _ q142) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 24))) q292 :); have q297 := (fun (q140 : ¬Tropic.Promo q13 true q16 q31) =>
                             have q294 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q34 23 q31 6299 rfl rfl) q140 :); have q295 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 23))) q294
                             (Tropic.Pack.spot (Nat.pow 6299 7)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q90 q91) :); (Tropic.Lin.finish q13 q34 true q16 true (Tropic.Pack.spot (Nat.pow 6299 8)) (Tropic.spot_intro q13 q34 8 q16 6299 rfl rfl)
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 23)) (Tropic.Pack.spot (Nat.pow 6299 24))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 6299 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 7)) (Tropic.Pack.spot (Nat.pow 6299 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 3))))))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 24)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 23))) (Tropic.Pack.spot (Nat.pow 6299 7)))) (Tropic.Lin.plus _ _ _ _ _ q293 _ q295) 0
                             (@Tropic.checked q13 q34 _ 6299 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q13 q17 q16) (@And.left _ _ (@Slack_growth _))) :) :); have q298 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q297) :);
                             have q300 := (Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q13 q34 8 q16 6299 rfl rfl) _ _ (Tropic.spot_intro q13 q34 23 q31 6299 rfl rfl) q298 q19 (Tropic.Mag.twoMark q13 (Scale.v G)) :);
                             have q301 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q13 q34 _ q38 _ _ (@Tropic.spot_intro q13 q34 13 _ 6299 rfl rfl) q16 _ (Tropic.spot_intro q13 q34 8 q16 6299 rfl rfl) (@Tropic.Step.cost_ub q13 q16 q50)
                             (@Tropic.Step.cmp_link q13 q38 q16 _ (@Tropic.Step.cost_lb q13 q16) q19) (Tropic.Mag.twoMark q13 (Scale.v G))) _ q300 :); have q302 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q36 _ q299) _ q301 :);
                             have q304 := (fun (q139 : ¬Tropic.Cmp q13 (Scale.v G) q14 q31) => have q303 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q34 23 q31 6299 rfl rfl) _ _
                             (Tropic.spot_intro q13 q34 1 q14 6299 rfl rfl) q139 (Tropic.Step.cmp_link _ q38 _ _ q298 q19) _ q302 (@Tropic.checked q13 q34 _ 6299 rfl rfl) :); (Tropic.Mag.finish _ _ q303 :) :); have q306 := (fun
                             (q138 : Tropic.Cmp q13 (Scale.v G) q8 q14) => @Iff.mp _ (¬Tropic.Cmp q13 (Scale.v G) q14 q31) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q8) q138) (Classical.byContradiction q304) :);
                             have q312 := (Tropic.Mag.weak _ _ _ _ _ _ q308 _ _ q309 q310 q151 q311 :); have q313 := (Tropic.Mag.plus _ _ _ _ q307 _ (Tropic.Mag.plus _ _ _ _ q148 _ q312) :); have q314 := (Tropic.Mag.plus _ _ _ _
                             (@Tropic.Mag.plus q13 q34 _ _ (@Tropic.Mag.times q13 q34 _ _ (@Tropic.Mag.strong q13 q34 _ _ q14 _ q309 q8 _ (Tropic.spot_intro q13 q34 3 q8 6299 rfl rfl) q306 q20) 799) _ (Tropic.Mag.times _ _ _ _ q235 8)) _
                             (@Tropic.Mag.plus q13 q34 _ _ (@Tropic.Mag.times q13 q34 _ _ (@Tropic.Mag.weak q13 q34 _ q38 q24 _ (Tropic.spot_intro q13 q34 4 q24 6299 rfl rfl) q2 _ (Tropic.spot_intro q13 q34 5 q2 6299 rfl rfl)
                             (Classical.byContradiction q119) q122 (Tropic.Mag.twoMark q13 (Scale.v G))) 8) _ (@Tropic.Mag.times q13 q34 _ _ (@Tropic.Mag.weak q13 q34 _ q38 q2 _ (Tropic.spot_intro q13 q34 5 q2 6299 rfl rfl) q21 _
                             (Tropic.spot_intro q13 q34 14 q21 6299 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q137) q128 (Tropic.Mag.twoMark q13 (Scale.v G))) 8)) :); have q315 := (Tropic.Mag.forceOut _ _ _ _ _ _
                             (Tropic.spot_intro q13 q34 1 q14 6299 rfl rfl) _ _ (Tropic.spot_intro q13 q34 3 q8 6299 rfl rfl) q306 q20 _ (Tropic.Mag.plus _ _ _ _ q313 _ q314) (@Tropic.checked q13 q34 _ 6299 rfl rfl) :);
                             (Tropic.Mag.finish _ _ q315 :) :); have q317 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q34 14 q21 6299 rfl rfl) q316 :); have q322 := (fun (q136 : ¬Tropic.Promo q13 true q2 q22) =>
                             have q318 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q34 0 q22 6299 rfl rfl) q136 :); have q319 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 14))) q317
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 0))) q318 :); have q320 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q34 _ q2 _ (@Tropic.Lin.radd q13 q34 q22 _
                             (@Tropic.spot_intro q13 q34 0 q22 6299 rfl rfl) q21 _ (@Tropic.spot_intro q13 q34 14 q21 6299 rfl rfl) q2 _ (Tropic.spot_intro q13 q34 5 q2 6299 rfl rfl) (@Tropic.Op.subRow q13 q2 q21))) _ q319 :);
                             (Tropic.Lin.finish q13 q34 true q2 true (Tropic.Pack.spot (Nat.pow 6299 5)) (Tropic.spot_intro q13 q34 5 q2 6299 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 0))
                             (Tropic.Pack.spot (Nat.pow 6299 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 6299 0))))) q320 0 (@Tropic.checked q13 q34 _ 6299 rfl rfl) q125 :) :); have q323 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q322) :); have q324 := (Tropic.Mag.plus _ _ _ _
                             (@Tropic.Mag.plus q13 q34 _ _ q36 _ (@Tropic.Mag.plus q13 q34 _ _ (Tropic.Mag.times _ _ _ _ q287 100) _ (@Tropic.Mag.times q13 q34 _ _ q86 100))) _ (@Tropic.Mag.plus q13 q34 _ _ q235 _
                             (@Tropic.Mag.plus q13 q34 _ _ (@Tropic.Mag.weak q13 q34 _ q38 q24 _ (Tropic.spot_intro q13 q34 4 q24 6299 rfl rfl) q2 _ (Tropic.spot_intro q13 q34 5 q2 6299 rfl rfl) (Classical.byContradiction q119) q122
                             (Tropic.Mag.twoMark q13 (Scale.v G))) _ (@Tropic.Mag.weak q13 q34 _ q38 q2 _ (Tropic.spot_intro q13 q34 5 q2 6299 rfl rfl) q22 _ (Tropic.spot_intro q13 q34 0 q22 6299 rfl rfl) q323 q128 (Tropic.Mag.twoMark q13
                             (Scale.v G))))) :); have q326 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q34 0 q22 6299 rfl rfl) _ _ q309 q135 (Tropic.Step.cmp_link _ q38 _ _ q323 q128) _ q324 q325 :);
                             (Tropic.Mag.finish _ _ q326 :)
                           exact Classical.byContradiction q327))
  exact (sub_le_iff_le_add.mp (abs_le.mp
    (p.pair S S _ (m.mono s).compatible)).2).trans
      (add_le_add_right (by
        (suffices q0 : ∀ (i : NSA.Obj.El Time), (ravg fun w => ravg fun b => d2 (shortRead Y S i w b) fun z => shortRead Y S i w b (HEquiv.eval (act (align (ieval f c))) z)) ≤ 2 * dust r from (by
            set_option backward.isDefEq.respectTransparency false in
            let q4 : (Space.{1}) := internalSpace Dyn
            have q7 := @instAirProdObj _ _ (@instAirOfSmallRoot _ instSmallRootSize) (@instAirOfSmallRoot _ instSmallRootSize)
            have q8 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ instSmallRootTime q7)
            have q11 := @instHFiniteProdObj _ _ (instHFiniteHFin (short + 1)) (instHFiniteHFin (short + 1))
            have q15 := @instNonemptyElProdObj _ _ instNonemptyElSize instNonemptyElSize
            have q24 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
            have q25 := @instAirArrOfSmallRoot _ _ instSmallRootTime (@instAirOfSmallRoot _ q24)
            have q29 := @instHFiniteArr _ _ (instHFiniteHFin rounds) (@instHFiniteFixedOfFinite _ Bool.instFinite)
            have q43 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
            have q44 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q24)
            have q45 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q43 q44)
            have q49 := @instNonemptyElProdObj _ _ (@tape_nonempty Col Row) (@tape_nonempty Col Row)
            have q74 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
            let q81 := Space.witness q4
            have q82 := @testable_prod _ _ q45 q45
            have q85 := @packet_nonempty (HFin rounds)
            have q87 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Time) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Stream q1 :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
              (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => q8) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => q8)) :); have q12 := (fun (q10 : NSA.Obj.El q1.obj) => @instHFiniteArr _ _ (instHFiniteHFin rounds) q11 :);
              have q13 := (@Plot.app _ _ _ _ _ _ _ _ q9 q12 (plot_proof q12) :); have q16 := (fun (q14 : NSA.Obj.El q1.obj) => @instNonemptyElArr (HFin rounds) _ q15 :); have q17 := (@Plot.app _ _ _ _ _ _ _ _ q13 q16 (plot_proof q16) :);
              have q84 := (fun (q18 : Probe) (q19 : NSA.Obj.El (Arr q18.obj q1.obj)) (q20 : NSA.Obj.El q18.obj → NSA.Obj.El Stream) (q21 : Plot q20) => have q22 := (@legal_auto _ _ _ (NSA.instAllLegalEl
              (GermKit.U.standard Type)) Flip q18 :); have q26 := (fun (q23 : NSA.Obj.El q18.obj) => @instTestableOfAir _ q25 :); have q27 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q18) q22) q26 (plot_proof q26) :);
              have q30 := (plot_proof (fun (q28 : NSA.Obj.El q18.obj) => q29) :); have q31 := (@Plot.app _ _ _ _ _ _ _ _ q27 (fun (q28 : NSA.Obj.El q18.obj) => q29) q30 :); have q33 := (fun (q32 : NSA.Obj.El q18.obj) => @packet_nonempty
              (HFin rounds) :); have q34 := (@Plot.app _ _ _ _ _ _ _ _ q31 q33 (plot_proof q33) :); have q80 := (fun (q35 : Probe) (q36 : NSA.Obj.El (Arr q35.obj q18.obj)) (q37 : NSA.Obj.El q35.obj → NSA.Obj.El Flip) (q38 : Plot q37) =>
              have q39 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q35 :); have q40 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) World q35 :); have q41 := (Plot.app (Plot.app (@legal_d2 G κ C q35) q39) q40 :);
              have q46 := (fun (q42 : NSA.Obj.El q35.obj) => @testable_prod _ _ q45 q45 :); have q47 := (@Plot.app _ _ _ _ _ _ _ _ q41 q46 (plot_proof q46) :); have q50 := (plot_proof (fun (q48 : NSA.Obj.El q35.obj) => q49) :);
              have q51 := (@Plot.app _ _ _ _ _ _ _ _ q47 (fun (q48 : NSA.Obj.El q35.obj) => q49) q50 :); have q52 := (Plot.app (Plot.app (@legal_shortRead G κ C q35) q39) (ly q35) :); have q53 := (@legal_auto _ _ _
              (NSA.instAllLegalEl Mask) S q35 :); have q54 := (Plot.app (@legal_ieval_const q35.obj q18.obj q36 q35) (plot_id q35) :); have q55 := (Plot.app (@legal_ieval_const q18.obj q1.obj q19 q35) q54 :); have q56 := (Plot.app
              (Plot.app q52 q53) (Plot.app (Plot.asLegal q3 q35) q55) :); have q57 := (Plot.app q56 (Plot.app (Plot.asLegal q21 q35) q54) :); have q78 := (fun (q58 : Probe) (q59 : NSA.Obj.El (Arr q58.obj q35.obj))
              (q60 : NSA.Obj.El q58.obj → NSA.Obj.El World) (q61 : Plot q60) => have q62 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q58 :); have q63 := (Plot.app (Plot.app (@legal_shortRead G κ C q58) q62) (ly q58) :);
              have q64 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) S q58 :); have q65 := (Plot.app (@legal_ieval_const q58.obj q35.obj q59 q58) (plot_id q58) :); have q66 := (Plot.app (@legal_ieval_const q35.obj q18.obj q36 q58) q65 :);
              have q67 := (Plot.app (@legal_ieval_const q18.obj q1.obj q19 q58) q66 :); have q68 := (Plot.app (Plot.app q63 q64) (Plot.app (Plot.asLegal q3 q58) q67) :); have q69 := (Plot.app q68 (Plot.app (Plot.asLegal q21 q58) q66) :);
              have q70 := (Plot.app q69 (Plot.app (Plot.asLegal q38 q58) q65) :); have q73 := (fun (q71 : NSA.Obj.El q58.obj) => @HEquiv.eval._proof_1 World World (act (align (ieval f c))) (q60 q71) :); have q75 := (@legal_auto _ _ _ q74
              (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv World World) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty World) World) (act (align (ieval f c)))) q58 :); have q76 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q75 q61 :);
              (@Plot.app _ _ _ _ _ _ _ _ q70 (fun i => HEquiv.eval (act (align (ieval f c))) (q60 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q73 q76) :) :); have q79 := (@plot_fun q35 (fun i => NSA.Obj.El World) (fun i x => Obj.Flag V) q4
              (Flag.space C) (fun i => instLawElInternalSpaceDyn World) (fun i x => Flag.instLawSpace) (fun i z => shortRead Y S (q2 (ieval q19 (ieval q36 i))) (q20 (ieval q36 i)) (q37 i) (HEquiv.eval (act (align (ieval f c))) z)) q78 :);
              (Plot.app (Plot.app q51 (Plot.app q57 q38)) q79 :) :); have q83 := (@plot_fun q18 (fun i => NSA.Obj.El Flip) (fun i x => Scale.R G) q4 q81 (fun i => instLawElInternalSpaceDyn Flip) (fun i x =>
              Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => d2 (shortRead Y S (q2 (ieval q19 i)) (q20 i) b) fun z => shortRead Y S (q2 (ieval q19 i)) (q20 i) b (HEquiv.eval (act (align (ieval f c))) z)) q80 :);
              (Plot.app q34 q83 :) :); have q86 := (@plot_fun q1 (fun i => NSA.Obj.El Stream) (fun i x => Scale.R G) q4 q81 (fun i => instLawElInternalSpaceDyn Stream) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i w => ravg
              fun b => d2 (shortRead Y S (q2 i) w b) fun z => shortRead Y S (q2 i) w b (HEquiv.eval (act (align (ieval f c))) z)) q84 :); (Plot.app q17 q86 :)
            have q88 := @instHFiniteArr _ _ (instHFiniteHFin rounds) q11
            have q89 := @instNonemptyElArr (HFin rounds) _ q15
            have q90 := @legal_fun (NSA.Obj.El Time) (fun x => Scale.R G) q4 q81 (instLawElInternalSpaceDyn Time) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun w => ravg fun b => d2 (shortRead Y S i w b) fun z =>
              shortRead Y S i w b (HEquiv.eval (act (align (ieval f c))) z)) q87
            have q91 := instHFiniteHFin rounds
            have q92 := @instTestableOfAir _ (@instAirOfSmallRoot _ instSmallRootTime)
            have q93 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif Time)) q92
            have q94 := @instModMassMeasure Time G (HDist.unif Time)
            have q95 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Time) ravg (instSummatorRElReval (HDist.measure (HDist.unif Time))) (fun i => ravg fun w => ravg fun b => d2 (shortRead Y S i w b) fun z => shortRead Y S i w b
              (HEquiv.eval (act (align (ieval f c))) z)) q90
            have q96 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
            have q97 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q93) (2 * dust r) rfl
            have q98 := @instSupportSupp Time (HDist.measure (HDist.unif Time))
            have q99 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q93 q94 _ q98
            have q100 := @Scale.instIsStrictOrderedRingR G
            exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q95 q97 True.intro q0)); intro; 
                          (suffices q0 : (by rename_i qi1; exact (∀ (i : NSA.Obj.El Stream), (ravg fun b => d2 (shortRead Y S qi1 i b) fun z => shortRead Y S qi1 i b (HEquiv.eval (act (align (ieval f c))) z)) ≤ 2 * dust r) : Prop) from (by
                              rename_i qi1
                              set_option backward.isDefEq.respectTransparency false in
                              let q4 := internalSpace Dyn
                              have q7 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                              have q8 := @instAirArrOfSmallRoot _ _ instSmallRootTime (@instAirOfSmallRoot _ q7)
                              have q12 := @instHFiniteArr _ _ (instHFiniteHFin rounds) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                              have q26 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                              have q27 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q7)
                              have q28 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q26 q27)
                              have q32 := @instNonemptyElProdObj _ _ (@tape_nonempty Col Row) (@tape_nonempty Col Row)
                              have q55 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
                              have q62 := @testable_prod _ _ q28 q28
                              have q64 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Stream) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip q1 :); have q9 := (fun
                                (q6 : NSA.Obj.El q1.obj) => @instTestableOfAir _ q8 :); have q10 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg G q1) q5) q9 (plot_proof q9) :); have q13 := (plot_proof (fun (q11 : NSA.Obj.El q1.obj) =>
                                q12) :); have q14 := (@Plot.app _ _ _ _ _ _ _ _ q10 (fun (q11 : NSA.Obj.El q1.obj) => q12) q13 :); have q16 := (fun (q15 : NSA.Obj.El q1.obj) => @packet_nonempty (HFin rounds) :);
                                have q17 := (@Plot.app _ _ _ _ _ _ _ _ q14 q16 (plot_proof q16) :); have q61 := (fun (q18 : Probe) (q19 : NSA.Obj.El (Arr q18.obj q1.obj)) (q20 : NSA.Obj.El q18.obj → NSA.Obj.El Flip) (q21 : Plot q20) =>
                                have q22 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q18 :); have q23 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) World q18 :); have q24 := (Plot.app (Plot.app
                                (@legal_d2 G κ C q18) q22) q23 :); have q29 := (fun (q25 : NSA.Obj.El q18.obj) => @testable_prod _ _ q28 q28 :); have q30 := (@Plot.app _ _ _ _ _ _ _ _ q24 q29 (plot_proof q29) :); have q33 := (plot_proof
                                (fun (q31 : NSA.Obj.El q18.obj) => q32) :); have q34 := (@Plot.app _ _ _ _ _ _ _ _ q30 (fun (q31 : NSA.Obj.El q18.obj) => q32) q33 :); have q35 := (Plot.app (Plot.app (@legal_shortRead G κ C q18) q22)
                                (ly q18) :); have q36 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) S q18 :); have q37 := (@legal_auto _ _ _ (NSA.instAllLegalEl Time) qi1 q18 :); have q38 := (Plot.app
                                (@legal_ieval_const q18.obj q1.obj q19 q18) (plot_id q18) :); have q39 := (Plot.app (Plot.app (Plot.app q35 q36) q37) (Plot.app (Plot.asLegal q3 q18) q38) :); have q59 := (fun (q40 : Probe) (q41 : NSA.Obj.El
                                (Arr q40.obj q18.obj)) (q42 : NSA.Obj.El q40.obj → NSA.Obj.El World) (q43 : Plot q42) => have q44 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q40 :); have q45 := (Plot.app (Plot.app
                                (@legal_shortRead G κ C q40) q44) (ly q40) :); have q46 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) S q40 :); have q47 := (@legal_auto _ _ _ (NSA.instAllLegalEl Time) qi1 q40 :); have q48 := (Plot.app
                                (@legal_ieval_const q40.obj q18.obj q41 q40) (plot_id q40) :); have q49 := (Plot.app (@legal_ieval_const q18.obj q1.obj q19 q40) q48 :); have q50 := (Plot.app (Plot.app (Plot.app q45 q46) q47) (Plot.app
                                (Plot.asLegal q3 q40) q49) :); have q51 := (Plot.app q50 (Plot.app (Plot.asLegal q21 q40) q48) :); have q54 := (fun (q52 : NSA.Obj.El q40.obj) => @HEquiv.eval._proof_1 World World (act (align (ieval f c)))
                                (q42 q52) :); have q56 := (@legal_auto _ _ _ q55 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv World World) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty World) World) (act (align (ieval f c)))) q40 :);
                                have q57 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q56 q43 :); (@Plot.app _ _ _ _ _ _ _ _ q51 (fun i => HEquiv.eval (act (align (ieval f c))) (q42 i))
                                (@Transfer.Prog.plot_read _ _ _ _ _ _ q54 q57) :) :); have q60 := (@plot_fun q18 (fun i => NSA.Obj.El World) (fun i x => Obj.Flag V) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn World) (fun i x =>
                                Flag.instLawSpace) (fun i z => shortRead Y S qi1 (q2 (ieval q19 i)) (q20 i) (HEquiv.eval (act (align (ieval f c))) z)) q59 :); (Plot.app (Plot.app q34 (Plot.app q39 q21)) q60 :) :); have q63 := (@plot_fun q1
                                (fun i => NSA.Obj.El Flip) (fun i x => Scale.R G) q4 (Space.witness q4) (fun i => instLawElInternalSpaceDyn Flip) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => d2 (shortRead Y S qi1
                                (q2 i) b) fun z => shortRead Y S qi1 (q2 i) b (HEquiv.eval (act (align (ieval f c))) z)) q61 :); (Plot.app q17 q63 :)
                              have q65 := @packet_nonempty (HFin rounds)
                              have q66 := @legal_fun (NSA.Obj.El Stream) (fun x => Scale.R G) q4 (Space.witness q4) (instLawElInternalSpaceDyn Stream) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun b => d2
                                (shortRead Y S qi1 i b) fun z => shortRead Y S qi1 i b (HEquiv.eval (act (align (ieval f c))) z)) q64
                              have q67 := @instHFiniteProdObj _ _ (instHFiniteHFin (short + 1)) (instHFiniteHFin (short + 1))
                              have q68 := @instHFiniteArr _ _ (instHFiniteHFin rounds) q67
                              have q69 := @instNonemptyElProdObj _ _ instNonemptyElSize instNonemptyElSize
                              have q70 := @instNonemptyElArr (HFin rounds) _ q69
                              have q71 := @instAirProdObj _ _ (@instAirOfSmallRoot _ instSmallRootSize) (@instAirOfSmallRoot _ instSmallRootSize)
                              have q72 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ instSmallRootTime q71)
                              have q73 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif Stream)) q72
                              have q74 := @instModMassMeasure Stream G (HDist.unif Stream)
                              have q75 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Stream) ravg (instSummatorRElReval (HDist.measure (HDist.unif Stream))) (fun i => ravg fun b => d2 (shortRead Y S qi1 i b) fun z =>
                                shortRead Y S qi1 i b (HEquiv.eval (act (align (ieval f c))) z)) q66
                              have q76 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                              have q77 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q73) (2 * dust r) rfl
                              have q78 := @instSupportSupp Stream (HDist.measure (HDist.unif Stream))
                              have q79 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q73 q74 _ q78
                              have q80 := @Scale.instIsStrictOrderedRingR G
                              exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q75 q77 True.intro q0)); intro; 
                                            (suffices q0 : (by rename_i qi1 qi2; exact (∀ (i : NSA.Obj.El Flip), (d2 (shortRead Y S qi1 qi2 i) fun z => shortRead Y S qi1 qi2 i (HEquiv.eval (act (align
                                                                 (ieval f c))) z)) ≤ 2 * dust r) : Prop) from (by
                                                rename_i qi1 qi2
                                                set_option backward.isDefEq.respectTransparency false in
                                                have q7 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                                                have q8 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                                                have q9 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q8)
                                                have q10 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q7 q9)
                                                have q14 := @instNonemptyElProdObj _ _ (@tape_nonempty Col Row) (@tape_nonempty Col Row)
                                                have q36 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
                                                have q42 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Flip) (q3 : Plot q2) => have q4 := (Plot.app (@legal_d2 G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :);
                                                  have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) World q1 :); have q11 := (fun (q6 : NSA.Obj.El q1.obj) => @testable_prod _ _ q10 q10 :);
                                                  have q12 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q4 q5) q11 (plot_proof q11) :); have q15 := (plot_proof (fun (q13 : NSA.Obj.El q1.obj) => q14) :); have q16 := (@Plot.app _ _ _ _ _ _ _ _ q12
                                                  (fun (q13 : NSA.Obj.El q1.obj) => q14) q15 :); have q17 := (Plot.app (@legal_shortRead G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q18 := (Plot.app (Plot.app q17
                                                  (ly q1)) (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) S q1) :); have q19 := (@legal_auto _ _ _ (NSA.instAllLegalEl Time) qi1 q1 :); have q20 := (@legal_auto _ _ _
                                                  (NSA.instAllLegalEl Stream) qi2 q1 :); have q21 := (Plot.app q16 (Plot.app (Plot.app (Plot.app q18 q19) q20) q3) :); have q40 := (fun (q22 : Probe) (q23 : NSA.Obj.El (Arr q22.obj q1.obj))
                                                  (q24 : NSA.Obj.El q22.obj → NSA.Obj.El World) (q25 : Plot q24) => have q26 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q22 :); have q27 := (Plot.app (Plot.app
                                                  (@legal_shortRead G κ C q22) q26) (ly q22) :); have q28 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) S q22 :); have q29 := (@legal_auto _ _ _ (NSA.instAllLegalEl Time) qi1 q22 :);
                                                  have q30 := (@legal_auto _ _ _ (NSA.instAllLegalEl Stream) qi2 q22 :); have q31 := (Plot.app (@legal_ieval_const q22.obj q1.obj q23 q22) (plot_id q22) :); have q32 := (Plot.app (Plot.app
                                                  (Plot.app (Plot.app q27 q28) q29) q30) (Plot.app (Plot.asLegal q3 q22) q31) :); have q35 := (fun (q33 : NSA.Obj.El q22.obj) => @HEquiv.eval._proof_1 World World (act (align (ieval f c)))
                                                  (q24 q33) :); have q37 := (@legal_auto _ _ _ q36 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv World World) (Transfer.Prog.push
                                                  ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty World) World) (act (align
                                                  (ieval f c)))) q22 :); have q38 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q37 q25 :); (@Plot.app _ _ _ _ _ _ _ _ q32 (fun i => HEquiv.eval (act (align (ieval f c))) (q24 i))
                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q35 q38) :) :); have q41 := (@plot_fun q1 (fun i => NSA.Obj.El World) (fun i x => Obj.Flag V) (internalSpace Dyn) (Flag.space C) (fun i =>
                                                  instLawElInternalSpaceDyn World) (fun i x => Flag.instLawSpace) (fun i z => shortRead Y S qi1 qi2 (q2 i) (HEquiv.eval (act (align (ieval f c))) z)) q40 :); (Plot.app q21 q41 :)
                                                have q43 := @testable_prod _ _ q10 q10
                                                have q44 := @legal_fun (NSA.Obj.El Flip) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Flip) (fun x =>
                                                  Scale.instLawRWitnessInternalSpaceDyn G) (fun i => d2 (shortRead Y S qi1 qi2 i) fun z => shortRead Y S qi1 qi2 i (HEquiv.eval (act (align (ieval f c))) z)) q42
                                                have q45 := @instHFiniteArr _ _ (instHFiniteHFin rounds) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                                have q46 := @packet_nonempty (HFin rounds)
                                                have q47 := @instAirArrOfSmallRoot _ _ instSmallRootTime (@instAirOfSmallRoot _ q8)
                                                have q48 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif Flip)) (@instTestableOfAir _ q47)
                                                have q49 := @instModMassMeasure Flip G (HDist.unif Flip)
                                                have q50 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Flip) ravg (instSummatorRElReval (HDist.measure (HDist.unif Flip))) (fun i => d2 (shortRead Y S qi1 qi2 i) fun z =>
                                                  shortRead Y S qi1 qi2 i (HEquiv.eval (act (align (ieval f c))) z)) q44
                                                have q51 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                have q52 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q48) (2 * dust r) rfl
                                                have q53 := @instSupportSupp Flip (HDist.measure (HDist.unif Flip))
                                                have q54 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q48 q49 _ q53
                                                have q55 := @Scale.instIsStrictOrderedRingR G
                                                exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q50 q52 True.intro q0)); intro
        apply h.gated (by (suffices q0 : ∀ (capture : ℕ) (i : Fin capture), i.val ≤ capture from (by
                              set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 _ _
                              have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 rounds q2) => have q16 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i)))
                                (q6 : Rep q4.stage qi1 q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rounds _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                have q8 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin rounds) _ qi1 _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 rounds qi1) _ q8 :);
                                have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval qi1) _ (fun i => (q5 i).val) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                (fixed ℕ) _ rounds _ (fun i => q2 (q4.run i)) q10 (Rep.reidx q3 q4) :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q14 := (fun (q13 : ShelfModel.Sample) => q0 (q2
                                (q4.run q13)) (q5 q13) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q12 q14) :) :); (Transfer.discharge _ _ Time _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
                              exact Transfer.doneClose _ _ q20); rename_i qc2 _ _; clear qc2; intro capture _); omega)
        exact fun _ _ => (m.mono (by intro i; simp; tauto)).pure) _)

omit h p in
theorem himage_fix {I : NSA.Obj.{0}} {q : HPerm I} {S}
    (u : ∀ i ∈ S, q i = i) : himage q S = S := by
  (suffices qqq0 : ∀ {I : Type} {S : Finset I} {q : I ≃ I}, (∀ i ∈ S, DFunLike.coe q i = i) → Finset.map (Equiv.toEmbedding q) S = S from (by
      set_option backward.isDefEq.respectTransparency false in
      have qq46 := fun (qq1 : ShelfModel.Stage) => have qq44 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 I qq2) => have qq42 := (fun (qq4 : Reidx qq1) (qq5 : (i : ShelfModel.Sample) → Finset (qq2 (qq4.run i)))
        (qq6 : Rep qq4.stage S qq5) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq2 (qq4.run i)) (@Transfer.Prog.models_empty qq4.stage) (Rep.reidx qq3 qq4) :);
        have qq8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq2 (qq4.run i)) qq7 (Rep.reidx qq3 qq4) :); have qq9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ qq8 :);
        have qq41 := (fun (qq10 : Reidx qq4.stage) (qq11 : (i : ShelfModel.Sample) → qq2 (qq4.run (qq10.run i)) ≃ qq2 (qq4.run (qq10.run i))) (qq12 : Rep qq10.stage q qq11) => have qq27 := (fun (qq13 : NSA.Obj.El I)
        (qq14 : Reidx qq10.stage) (qq15 : (i : ShelfModel.Sample) → qq2 (qq4.run (qq10.run (qq14.run i)))) (qq16 : Rep qq14.stage qq13 qq15) => have qq17 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq4) qq10) qq14 :);
        have qq18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq2 (qq4.run (qq10.run (qq14.run i)))) (@Transfer.Prog.models_empty qq14.stage) qq17 :); have qq19 := (Transfer.Prog.models_push _
        (fun ρ => Finset ρ.2) (HFinset I) _ S _ (fun i => qq5 (qq10.run (qq14.run i))) qq18 (Rep.reidx (Rep.reidx qq6 qq10) qq14) :); have qq20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ qq13 _ qq15 qq19 qq16 :);
        have qq21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ qq20 :); have qq22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq2 (qq4.run (qq10.run (qq14.run i)))) qq18 qq17 :);
        have qq23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) _ q _ (fun i => qq11 (qq14.run i)) qq22 (Rep.reidx qq12 qq14) :); have qq24 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ qq13 _ qq15 qq23 qq16 :); have qq25 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 I I q qq13) _ qq24 :); have qq26 := (Transfer.tr_eq _ _ (HEquiv.eval q qq13) _ _ _ qq25 qq16 :);
        (Transfer.tr_arrow _ _ _ _ qq21 qq26 :) :); have qq28 := (Transfer.tr_all _ _ (fun i => i ∈ S → HEquiv.eval q i = i) (fun i i_1 => i_1 ∈ qq5 (qq10.run i) → DFunLike.coe (qq11 i) i_1 = i_1) (Rep.reidx
        (Rep.reidx qq3 qq4) qq10) qq27 :); have qq40 := (fun (qq29 : Reidx qq10.stage) (qq30 : ∀ (i : ShelfModel.Sample), ∀ i_1 ∈ qq5 (qq10.run (qq29.run i)), DFunLike.coe (qq11 (qq29.run i)) i_1 = i_1) => have qq31 := (Rep.reidx (Rep.reidx
        (Rep.reidx qq3 qq4) qq10) qq29 :); have qq32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq2 (qq4.run (qq10.run (qq29.run i)))) (@Transfer.Prog.models_empty qq29.stage) qq31 :);
        have qq33 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm I) _ q _ (fun i => qq11 (qq29.run i)) qq32 (@Rep.reidx _ _ _ q qq11 qq12 qq29) :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2)
        (HFinset I) _ S _ (fun i => qq5 (qq10.run (qq29.run i))) qq33 (Rep.reidx (Rep.reidx qq6 qq10) qq29) :); have qq35 := (Transfer.Prog.rep_read _ _ _ _ _ (@himage._proof_1 I q S) _ qq34 :); have qq36 := (Transfer.tr_eq _ _
        (himage q S) _ _ _ qq35 (Rep.reidx (Rep.reidx qq6 qq10) qq29) :); have qq38 := (fun (qq37 : ShelfModel.Sample) => qqq0 (qq30 qq37) :); (Transfer.doneBase qq29.stage _ (Transfer.finish _ _ qq36 qq38) :) :);
        (Transfer.dischargeProof _ _ _ u _ qq28 qq40 :) :); (Transfer.discharge _ _ (HPerm I) _ _ qq9 qq41 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType qq1 _ _ _ _ (@Transfer.Prog.models_push qq1
        (PUnit.{1}) _ _ _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3)) qq42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq44 :)
      exact Transfer.doneClose _ _ qq46); clear I q S u; intro I S q u)
  apply Finset.eq_of_subset_of_card_le _ (by simp)
  intro i m; obtain ⟨j,k,rfl⟩ := Finset.mem_map.mp m
  simpa [u j k] using k

set_option maxHeartbeats 4000000 in
theorem print_perm (S q) (m : Local q deck) :
    d2 (Z S) (fun x => Z (himage q S) (ren q x)) / W.dim ≤ mist r := by
  have ly : Legal Y := h.legal
  refine le_trans (b := dust r + 3*dust r) ?_
    (by unfold dust mist; (set_option backward.isDefEq.respectTransparency false in
                           let qq2 : (Hy ℝ) := hnatCast cols
                           let qq3 := Scale.res G qq2
                           let qq4 := r / qq3 ^ 8
                           have qq5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                           let qq6 := 3 * qq4
                           let qq7 := qq4 + qq6
                           let qq8 : (Hy ℝ) := hnatCast Current.base
                           let qq9 := Scale.res G qq8
                           let qq10 := r / qq9 ^ 37
                           have qq12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let qq13 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq12 }
                           let qq14 := Tropic.Step.one qq13
                           let qq16 := Slack 700000000
                           let qq17 := Tropic.Step.zero qq13
                           have qq19 := fun (qq15 : Tropic.Good qq13 false false qq16) => @Iff.mp (0 < qq16) (¬Tropic.Good qq13 true true qq16) (Tropic.Op.ltNot qq13 qq17 qq16) (@And.left _ _ (@Slack_growth _))
                             (Tropic.Step.of_zero qq13 qq16 true qq15)
                           have qq20 := Tropic.Step.cmp_link qq13 (Scale.v root) qq16 qq14 (@And.right _ _ (@SlackS_cmp _)) qq19
                           let qq21 := Scale.R.val qq3
                           let qq22 := qq2 - qq21
                           let qq23 := Tropic.Step.cost qq13 qq8
                           let qq24 := qq8 ^ 100
                           let qq25 := Tropic.Step.cost qq13 (Scale.v root)
                           have qq26 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           let qq27 := Scale.R.val r / Scale.R.val (qq3 ^ 8)
                           let qq28 := Scale.R.val r / Scale.R.val (qq9 ^ 37)
                           let qq29 := Tropic.Op.sub qq13 (Scale.R.val qq4 + Scale.R.val qq6) qq28
                           let qq30 := qq21 ^ 8
                           let qq31 := Scale.R.val qq9
                           let qq32 := qq8 - qq31
                           let qq33 := qq31 ^ 37
                           let qq34 := Tropic.Op.inv qq13 qq33
                           let qq35 := @Tropic.Basis.mk qq13 6299 (@Tropic.fork qq13 12 (Tropic.fork qq13 5 (Tropic.fork qq13 2 (Tropic.fork qq13 0 (fun h => qq22) (Tropic.fork qq13 1 (fun h => qq14) fun h => qq23)) (Tropic.fork qq13 3
                             (fun h => qq8) (Tropic.fork qq13 4 (fun h => qq24) fun h => qq2))) (Tropic.fork qq13 8 (Tropic.fork qq13 6 (fun h => Tropic.Op.sub qq13 qq2 qq24) (Tropic.fork qq13 7 (fun h => Tropic.Op.sub qq13 qq8 qq16)
                             fun h => qq16)) (Tropic.fork qq13 10 (Tropic.fork qq13 9 (fun h => qq25) fun h => Scale.v root) (Tropic.fork qq13 11 (fun h => 2) fun h => Tropic.Op.sub qq13 2 (Scale.v root))))) (@Tropic.fork qq13 19
                             (@Tropic.fork qq13 15 (@Tropic.fork qq13 13 (fun h => Tropic.Step.cost qq13 qq16) (@Tropic.fork qq13 14 (fun h => qq21) (fun (x47 : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                             (fixed ℝ)) _ (@Scale.R.val G 3) (Scale.R.val qq4)))) (Tropic.fork qq13 17 (Tropic.fork qq13 16 (fun h => qq27) fun h => Scale.R.val qq4 + Scale.R.val qq6) (Tropic.fork qq13 18 (fun h => qq29) fun h => qq28)))
                             (Tropic.fork qq13 22 (Tropic.fork qq13 20 (fun h => qq30) (Tropic.fork qq13 21 (fun h => Tropic.Op.inv qq13 qq30) fun h => Scale.R.val r)) (Tropic.fork qq13 24 (Tropic.fork qq13 23 (fun h => qq32) fun h => qq31)
                             (Tropic.fork qq13 25 (fun h => qq33) fun h => qq34)))))
                           have qq36 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq13 qq35 1 qq14 6299 rfl rfl)
                           have qq37 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq36)
                           let qq39 := Tropic.Step.two qq13
                           let qq42 := Q 509999999
                           have qq43 := @Iff.mp _ (¬Tropic.Cmp qq13 qq42 qq16 qq14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                           have qq44 := Tropic.Mag.ofUnit _ _ qq42 _ (Tropic.Mag.negUnit _ _ _ qq36)
                           have qq49 := Tropic.Mag.ofUnit _ _ qq42 _ qq36
                           have qq51 := fun (qq41 : Tropic.Cmp qq13 qq39 (Tropic.Step.cost qq13 qq16) qq14) => have qq45 := (Tropic.Mag.plus _ _ _ _ qq44 _ (@Tropic.Mag.weak qq13 qq35 qq42 qq39 _ _
                             (@Tropic.spot_intro qq13 qq35 13 _ 6299 rfl rfl) qq14 _ (Tropic.spot_intro qq13 qq35 1 qq14 6299 rfl rfl) qq41 (@Tropic.Step.cmp_link qq13 qq39 qq16 _ (@Tropic.Step.cost_lb qq13 qq16) qq19)
                             (@Tropic.Mag.twoMark qq13 qq42)) :); have qq46 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq13 qq35 13 _ 6299 rfl rfl) _ qq45 (@Tropic.checked qq13 qq35 _ 6299 rfl rfl) :);
                             have qq47 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq13 qq35 13 _ 6299 rfl rfl) qq46 :); have qq48 := (Tropic.Mag.plus _ _ _ _ qq47 _ (@Tropic.Mag.weak qq13 qq35 qq42 qq39 qq16 _
                             (Tropic.spot_intro qq13 qq35 8 qq16 6299 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq35 13 _ 6299 rfl rfl) (@Tropic.Step.cost_lb qq13 qq16) qq19 (@Tropic.Mag.twoMark qq13 qq42)) :);
                             have qq50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq35 1 qq14 6299 rfl rfl) _ _ (Tropic.spot_intro qq13 qq35 8 qq16 6299 rfl rfl) qq43 qq20 _ (Tropic.Mag.plus _ _ _ _ qq49 _ qq48)
                             (@Tropic.checked qq13 qq35 _ 6299 rfl rfl) :); (Tropic.Mag.finish _ _ qq50 :)
                           have qq52 := Tropic.Mag.ofUnit _ _ qq39 _ (Tropic.Mag.negUnit _ _ _ qq36)
                           have qq55 := fun (qq53 : Tropic.Good qq13 false false qq25) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq53)
                           have qq64 := fun (qq40 : Tropic.Cmp qq13 qq39 qq25 qq14) => have qq56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq35 9 qq25 6299 rfl rfl) _ _
                             (Tropic.spot_intro qq13 qq35 1 qq14 6299 rfl rfl) qq40 qq55 (Tropic.Mag.rootMark qq13 qq39) :); have qq57 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq13 qq35 9 qq25 6299 rfl rfl) _
                             (Tropic.Mag.plus _ _ _ _ qq52 _ qq56) (@Tropic.checked qq13 qq35 _ 6299 rfl rfl) :); have qq58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq35 8 qq16 6299 rfl rfl) _ _
                             (Tropic.spot_intro qq13 qq35 1 qq14 6299 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) qq19 qq57 :); have qq59 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq13 qq35 qq39 qq39 _ _
                             (@Tropic.spot_intro qq13 qq35 13 _ 6299 rfl rfl) qq16 _ (Tropic.spot_intro qq13 qq35 8 qq16 6299 rfl rfl) (@Tropic.Step.cost_ub qq13 qq16 qq51) (@Tropic.Step.cmp_link qq13 qq39 qq16 _
                             (@Tropic.Step.cost_lb qq13 qq16) qq19) (@Tropic.Mag.rootMark qq13 qq39)) _ qq58 :); have qq60 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq13 qq35 13 _ 6299 rfl rfl) _
                             (Tropic.Mag.plus _ _ _ _ qq52 _ qq59) (@Tropic.checked qq13 qq35 _ 6299 rfl rfl) :); have qq61 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq13 qq35 13 _ 6299 rfl rfl) qq60 :);
                             have qq62 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq39 _ qq36) _ qq61 :); have qq63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq35 1 qq14 6299 rfl rfl) _ _
                             (@Tropic.spot_intro qq13 qq35 13 _ 6299 rfl rfl) qq51 qq20 _ qq62 (@Tropic.checked qq13 qq35 _ 6299 rfl rfl) :); (Tropic.Mag.finish _ _ qq63 :)
                           have qq65 := Tropic.spot_intro qq13 qq35 10 (Scale.v root) 6299 rfl rfl
                           have qq66 := Tropic.Mag.weak _ _ _ qq39 _ _ (Tropic.spot_intro qq13 qq35 9 qq25 6299 rfl rfl) _ _ qq65 (Tropic.Step.cost_ub _ _ qq64) qq55 (Tropic.Mag.rootMark qq13 qq39)
                           have qq68 := Tropic.Lin.ofZero _ _ true qq14 _ (@Tropic.Lin.rzPlus qq13 qq35 _ (@Tropic.Lin.rscale qq13 qq35 _ _ (@Tropic.spot_intro qq13 qq35 11 _ 6299 rfl rfl) qq14 _
                             (Tropic.spot_intro qq13 qq35 1 qq14 6299 rfl rfl) 1 2 (@Tropic.Op.castRow qq13 2)) _ (@Tropic.Lin.radd qq13 qq35 _ _ (@Tropic.spot_intro qq13 qq35 12 _ 6299 rfl rfl) _ _ qq65 _ _
                             (@Tropic.spot_intro qq13 qq35 11 _ 6299 rfl rfl) (@Tropic.Op.subRow qq13 _ _)))
                           have qq69 := Tropic.spot_intro qq13 qq35 12 (Tropic.Op.sub qq13 2 (Scale.v root)) 6299 rfl rfl
                           have qq70 := @Iff.mp _ (Tropic.Good qq13 true true (Tropic.Op.sub qq13 2 (Scale.v root))) (Tropic.Op.leSub qq13 2 (Scale.v root)) (Scale.two_le (SlackS 700000000))
                           have qq73 := fun (qq67 : ¬Tropic.Promo qq13 true qq14 (Scale.v root)) => have qq71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 10))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq65 qq67)
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 12))) (Tropic.Lin.ofGood _ _ _ qq14 _ _ _ qq69 qq70) :);
                             (Tropic.Lin.finish qq13 qq35 true qq14 true (Tropic.Pack.spot (Nat.pow 6299 1)) (Tropic.spot_intro qq13 qq35 1 qq14 6299 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                (Tropic.Pack.spot (Nat.pow 6299 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6299 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 12)) (Tropic.Pack.spot
                                (Nat.pow 6299 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 6299 12))))) (Tropic.Lin.plus _ _ _ _ _ qq68 _ qq71) 1 (@Tropic.checked qq13 qq35 _ 6299 rfl rfl) (Tropic.Step.pos_one qq13) :)
                           have qq74 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq73)
                           have qq77 := fun (qq75 : Tropic.Good qq13 false false qq23) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq75)
                           have qq86 := fun (qq38 : Tropic.Cmp qq13 qq39 qq23 qq14) => have qq78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq35 2 qq23 6299 rfl rfl) _ _
                             (Tropic.spot_intro qq13 qq35 1 qq14 6299 rfl rfl) qq38 qq77 (Tropic.Mag.rootMark qq13 qq39) :); have qq79 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq13 qq35 2 qq23 6299 rfl rfl) _
                             (Tropic.Mag.plus _ _ _ _ qq52 _ qq78) (@Tropic.checked qq13 qq35 _ 6299 rfl rfl) :); have qq80 := (Tropic.Mag.weak _ _ _ _ _ _ qq65 _ _ (Tropic.spot_intro qq13 qq35 1 qq14 6299 rfl rfl) (@And.left _ _ root_cmp)
                             (Tropic.Step.cmp_link _ qq39 _ _ qq74 qq20) qq79 :); have qq81 := (Tropic.Mag.plus _ _ _ _ qq52 _ (Tropic.Mag.plus _ _ _ _ qq66 _ qq80) :); have qq82 := (Tropic.Mag.forceMark _ _ _ _ _
                             (Tropic.spot_intro qq13 qq35 9 qq25 6299 rfl rfl) _ qq81 (@Tropic.checked qq13 qq35 _ 6299 rfl rfl) :); have qq83 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro qq13 qq35 9 qq25 6299 rfl rfl) qq82 :);
                             have qq84 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq39 _ qq36) _ qq83 :); have qq85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq35 1 qq14 6299 rfl rfl) _ _
                             (Tropic.spot_intro qq13 qq35 9 qq25 6299 rfl rfl) qq64 qq20 _ qq84 (@Tropic.checked qq13 qq35 _ 6299 rfl rfl) :); (Tropic.Mag.finish _ _ qq85 :)
                           have qq87 := Tropic.Mag.weak _ _ _ qq39 _ _ (Tropic.spot_intro qq13 qq35 2 qq23 6299 rfl rfl) _ _ (Tropic.spot_intro qq13 qq35 3 qq8 6299 rfl rfl) (Tropic.Step.cost_ub _ _ qq86) qq77 (Tropic.Mag.twoMark qq13
                             (Scale.v G))
                           have qq89 := Tropic.Lin.ofZero _ _ true qq16 _ (@Tropic.Lin.rzNeg qq13 qq35 _ (@Tropic.Lin.radd qq13 qq35 _ _ (@Tropic.spot_intro qq13 qq35 7 _ 6299 rfl rfl) qq16 _
                             (Tropic.spot_intro qq13 qq35 8 qq16 6299 rfl rfl) qq8 _ (Tropic.spot_intro qq13 qq35 3 qq8 6299 rfl rfl) (@Tropic.Op.subRow qq13 qq8 qq16)))
                           have qq91 := Tropic.spot_intro qq13 qq35 7 (Tropic.Op.sub qq13 qq8 qq16) 6299 rfl rfl
                           have qq92 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq13 qq8 qq16) base_cast)
                           have qq95 := fun (qq88 : ¬Tropic.Cmp qq13 qq39 qq16 qq8) => have qq90 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq13 qq35 3 qq8 6299 rfl rfl) qq88 :); have qq93 := (Tropic.Lin.plus _ _ _ _
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 3))) qq90 (Tropic.Pack.spot (Nat.pow 6299 7)) (Tropic.Lin.ofGood _ _ _ qq16 _ _ _ qq91 qq92) :);
                             (Tropic.Lin.finish qq13 qq35 true qq16 true (Tropic.Pack.spot (Nat.pow 6299 8)) (Tropic.spot_intro qq13 qq35 8 qq16 6299 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 6299 7)) (Tropic.Pack.spot (Nat.pow 6299 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 3)))
                                (Tropic.Pack.spot (Nat.pow 6299 7)))) (Tropic.Lin.plus _ _ _ _ _ qq89 _ qq93) 0 (@Tropic.checked qq13 qq35 _ 6299 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq13 qq17 qq16) (@And.left _ _ (@Slack_growth _))) :)
                           have qq96 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq95) qq19
                           have qq97 := Tropic.Mag.plus _ _ _ _ qq37 _ (@Tropic.Mag.plus qq13 qq35 _ _ (@Tropic.Mag.weak qq13 qq35 _ _ _ _ qq65 qq14 _ (Tropic.spot_intro qq13 qq35 1 qq14 6299 rfl rfl) (@root_le G κ C V f X r Y h)
                             (Tropic.Step.cmp_link _ qq39 _ _ qq74 qq20) (@Tropic.Mag.rootMark qq13 _)) _ (@Tropic.Mag.weak qq13 qq35 _ qq39 qq25 _ (Tropic.spot_intro qq13 qq35 9 qq25 6299 rfl rfl) _ _ qq65
                             (Tropic.Step.cost_ub _ _ qq64) qq55 (Tropic.Mag.twoMark qq13 (Scale.v G))))
                           have qq98 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq13 qq35 9 qq25 6299 rfl rfl) _ qq97 (@Tropic.checked qq13 qq35 _ 6299 rfl rfl)
                           have qq99 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq35 3 qq8 6299 rfl rfl) _ _ (Tropic.spot_intro qq13 qq35 1 qq14 6299 rfl rfl) (@And.right _ _ root_cmp) qq96 qq98
                           have qq100 := Tropic.Mag.plus _ _ _ _ qq37 _ (Tropic.Mag.plus _ _ _ _ qq87 _ qq99)
                           have qq101 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq13 _ 2 _ 6299 rfl rfl) _ qq100 (@Tropic.checked qq13 qq35 _ 6299 rfl rfl)
                           have qq102 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro qq13 qq35 2 qq23 6299 rfl rfl) qq101
                           have qq103 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq13 _ _ _ (@Tropic.Mag.ofOne qq13 _ _ (@Tropic.spot_intro qq13 _ 1 qq14 6299 rfl rfl))) _ (Tropic.Mag.times _ _ _ _ qq102 100)
                           have qq106 := Tropic.spot_intro qq13 qq35 6 (Tropic.Op.sub qq13 qq2 qq24) 6299 rfl rfl
                           have qq107 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq13 qq2 qq24) cols_cast)
                           have qq112 := Tropic.Lin.ofZero _ _ true qq24 _ (@Tropic.Lin.rzNeg qq13 qq35 _ (@Tropic.Lin.radd qq13 qq35 _ _ qq106 qq24 _ (Tropic.spot_intro qq13 qq35 4 qq24 6299 rfl rfl) qq2 _
                             (Tropic.spot_intro qq13 qq35 5 qq2 6299 rfl rfl) (@Tropic.Op.subRow qq13 qq2 qq24)))
                           have qq114 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq13 qq2 qq24) cols_cast)
                           have qq118 := fun (qq116 : Tropic.Good qq13 true true qq24) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq95) qq19 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link qq13 qq8 qq24 99 rfl)
                             (@Tropic.Step.sign_zero qq13 qq24 (@Tropic.Step.pow_even qq13 qq8 qq24 50 rfl) qq116))
                           have qq120 := fun (qq111 : ¬Tropic.Cmp qq13 qq39 qq24 qq2) => have qq113 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq13 qq35 5 qq2 6299 rfl rfl) qq111 :); have qq115 := (Tropic.Lin.plus _ _ _ _
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 5))) qq113 (Tropic.Pack.spot (Nat.pow 6299 6)) (Tropic.Lin.ofGood _ _ _ qq24 _ _ _ qq106 qq114) :);
                             (Tropic.Lin.finish qq13 qq35 true qq24 true (Tropic.Pack.spot (Nat.pow 6299 4)) (Tropic.spot_intro qq13 qq35 4 qq24 6299 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 6299 6)) (Tropic.Pack.spot (Nat.pow 6299 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 5)))
                                (Tropic.Pack.spot (Nat.pow 6299 6)))) (Tropic.Lin.plus _ _ _ _ _ qq112 _ qq115) 0 (@Tropic.checked qq13 qq35 _ 6299 rfl rfl) qq118 :)
                           have qq123 := fun (qq121 : Tropic.Good qq13 false false qq24) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq95) qq19 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link qq13 qq8 qq24 99 rfl) qq121)
                           have qq126 := fun (qq110 : Tropic.Good qq13 true true qq2) => have qq124 := (Tropic.Step.sign_zero qq13 qq2 (trop_hnatCast cols) qq110 :);
                             (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq120) qq123 qq124 :)
                           have qq128 := fun (qq104 : ¬Tropic.Cmp qq13 qq39 qq2 qq24) => have qq105 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq13 qq35 4 qq24 6299 rfl rfl) qq104 :);
                             have qq108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 4))) qq105 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 6))) (Tropic.Lin.ofGood _ _ _ qq2 _ _ _ qq106 qq107) :);
                             have qq109 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq13 qq35 _ qq2 _ (@Tropic.Lin.radd qq13 qq35 _ _ (@Tropic.spot_intro qq13 qq35 6 _ 6299 rfl rfl) qq24 _
                             (Tropic.spot_intro qq13 qq35 4 qq24 6299 rfl rfl) qq2 _ (Tropic.spot_intro qq13 qq35 5 qq2 6299 rfl rfl) (@Tropic.Op.subRow qq13 qq2 qq24))) _ qq108 :);
                             (Tropic.Lin.finish qq13 qq35 true qq2 true (Tropic.Pack.spot (Nat.pow 6299 5)) (Tropic.spot_intro qq13 qq35 5 qq2 6299 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 6299 6)) (Tropic.Pack.spot (Nat.pow 6299 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 4))) (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 6299 6))))) qq109 0 (@Tropic.checked qq13 qq35 _ 6299 rfl rfl) qq126 :)
                           have qq129 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq120) qq123
                           have qq130 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq35 5 qq2 6299 rfl rfl) _ _ (Tropic.spot_intro qq13 qq35 4 qq24 6299 rfl rfl) (Classical.byContradiction qq128) qq129 (Tropic.Mag.twoMark qq13
                             (Scale.v G))
                           have qq131 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq13 qq35 _ _ (@Tropic.Mag.ofPow qq13 qq35 qq8 _ (Tropic.spot_intro qq13 qq35 3 qq8 6299 rfl rfl) qq24 _
                             (@Tropic.spot_intro qq13 qq35 4 qq24 6299 rfl rfl) 100 rfl qq96)) _ qq130
                           have qq132 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq13 qq35 _ _ (@Tropic.Mag.weak qq13 qq35 _ qq39 qq8 _ (Tropic.spot_intro qq13 qq35 3 qq8 6299 rfl rfl) qq23 _
                             (Tropic.spot_intro qq13 qq35 2 qq23 6299 rfl rfl) (@Tropic.Step.cost_lb qq13 qq8) qq96 (Tropic.Mag.twoMark qq13 (Scale.v G))) 100) _ qq131
                           have qq134 := fun (qq11 : ¬Tropic.Cmp qq13 (Scale.v G) qq2 qq14) => have qq133 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq13 _ 1 qq14 6299 rfl rfl) _ _
                             (@Tropic.spot_intro qq13 _ 5 qq2 6299 rfl rfl) qq11 qq20 _ (Tropic.Mag.plus _ _ _ _ qq103 _ qq132) (@Tropic.checked qq13 qq35 _ 6299 rfl rfl) :); (Tropic.Mag.finish _ _ qq133 :)
                           have qq135 := Tropic.Op.impApp _ _ (@Scale.res_approx G qq2) (Classical.byContradiction qq134)
                           have qq136 := @Iff.mp _ (¬Tropic.Cmp qq13 (Scale.v G) qq14 qq22) (@Iff.refl _) qq135
                           have qq142 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq13 qq35 23 qq32 6299 rfl rfl) _ _ (Tropic.spot_intro qq13 qq35 24 qq31 6299 rfl rfl) _ _ (Tropic.spot_intro qq13 qq35 3 qq8 6299 rfl rfl)
                             (Tropic.Op.subRow qq13 qq8 qq31)
                           have qq143 := Tropic.Lin.rzPlus _ _ _ qq142 _ (@Tropic.Lin.rzNeg qq13 qq35 _ (@Tropic.Lin.radd qq13 qq35 _ _ qq91 qq16 _ (Tropic.spot_intro qq13 qq35 8 qq16 6299 rfl rfl) qq8 _
                             (Tropic.spot_intro qq13 qq35 3 qq8 6299 rfl rfl) (@Tropic.Op.subRow qq13 qq8 qq16)))
                           have qq146 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq36) 8
                           have qq155 := Tropic.spot_intro qq13 qq35 22 (Scale.R.val r) 6299 rfl rfl
                           have qq159 := fun (qq156 : Tropic.Good qq13 false false (Scale.R.val r)) => have qq157 := (Tropic.Step.of_zero qq13 (Scale.R.val r) true qq156 :);
                             (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val r)) (¬Tropic.Good qq13 true true (Scale.R.val r)) (Tropic.Op.ltNot qq13 qq17 (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) (Charge.pos
                                (charge h))) qq157 :)
                           let qq169 := Scale.R.val qq7
                           let qq170 := Scale.R.val qq10
                           have qq178 := Tropic.Mag.weak _ _ _ _ _ _ qq155 _ _ (Tropic.spot_intro qq13 qq35 1 qq14 6299 rfl rfl) (@Scale.R.mod G r) qq159 (Tropic.Mag.rootMark qq13 (Scale.v G))
                           have qq180 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale qq13 qq35 _ _ (@Tropic.spot_intro qq13 qq35 15 _ 6299 rfl rfl) qq27 _ (Tropic.spot_intro qq13 qq35 16 qq27 6299 rfl rfl) 1 3
                             (@Tropic.Op.scaleMul qq13 _ qq27 _ 1 3 rfl (@Tropic.Op.castRow qq13 3)))
                           have qq181 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq13 qq35 qq27 _ (Tropic.spot_intro qq13 qq35 16 qq27 6299 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq35 15 _ 6299 rfl rfl) _ _
                             (@Tropic.spot_intro qq13 qq35 17 _ 6299 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg qq13 qq35 _ (@Tropic.Lin.radd qq13 qq35 qq29 _ (Tropic.spot_intro qq13 qq35 18 qq29 6299 rfl rfl) qq28 _
                             (@Tropic.spot_intro qq13 qq35 19 qq28 6299 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq35 17 _ 6299 rfl rfl) (@Tropic.Op.subRow qq13 _ qq28)))
                           have qq182 := Tropic.Lin.ofZero _ _ true qq29 _ (Tropic.Lin.rzPlus _ _ _ qq180 _ qq181)
                           have qq187 := fun (qq185 : ¬Tropic.Good qq13 true false (Scale.R.val r)) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val r)) (¬Tropic.Good qq13 true true (Scale.R.val r))
                             (Tropic.Op.ltNot qq13 qq17 (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) (Charge.pos (charge h))) (Tropic.Step.sign_cover _ _ qq185)
                           have qq211 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq13 qq35 0 qq22 6299 rfl rfl) _ _ (Tropic.spot_intro qq13 qq35 14 qq21 6299 rfl rfl) _ _ (Tropic.spot_intro qq13 qq35 5 qq2 6299 rfl rfl)
                             (Tropic.Op.subRow qq13 qq2 qq21)
                           have qq212 := Tropic.Lin.rzPlus _ _ _ qq211 _ (@Tropic.Lin.rzNeg qq13 qq35 _ (@Tropic.Lin.radd qq13 qq35 _ _ qq106 qq24 _ (Tropic.spot_intro qq13 qq35 4 qq24 6299 rfl rfl) qq2 _
                             (Tropic.spot_intro qq13 qq35 5 qq2 6299 rfl rfl) (@Tropic.Op.subRow qq13 qq2 qq24)))
                           have qq230 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit qq13 qq35 qq42 _ (@Tropic.Mag.negUnit qq13 qq35 _ (@Tropic.Mag.ofPow qq13 qq35 qq8 _ (Tropic.spot_intro qq13 qq35 3 qq8 6299 rfl rfl) qq24 _
                             (Tropic.spot_intro qq13 qq35 4 qq24 6299 rfl rfl) 100 rfl qq96))) 8
                           have qq231 := Tropic.Mag.plus _ _ _ _ qq230 _ (@Tropic.Mag.times qq13 qq35 qq42 _ (@Tropic.Mag.strong qq13 qq35 qq42 qq42 qq14 _ (Tropic.spot_intro qq13 qq35 1 qq14 6299 rfl rfl) qq16 _
                             (Tropic.spot_intro qq13 qq35 8 qq16 6299 rfl rfl) qq43 qq20) 762)
                           have qq236 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit qq13 qq35 _ (@Tropic.Mag.ofPow qq13 qq35 qq8 _ (Tropic.spot_intro qq13 qq35 3 qq8 6299 rfl rfl) qq24 _
                             (Tropic.spot_intro qq13 qq35 4 qq24 6299 rfl rfl) 100 rfl qq96))
                           have qq239 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq36) 800
                           have qq288 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro qq13 qq35 2 qq23 6299 rfl rfl)
                           have qq289 := Tropic.Mag.plus _ _ _ _ qq37 _ (Tropic.Mag.times _ _ _ _ qq288 100)
                           have qq300 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (@Tropic.spot_intro qq13 qq35 13 _ 6299 rfl rfl)
                           have qq308 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq36) 799
                           have qq309 := Tropic.spot_intro qq13 qq35 20 qq30 6299 rfl rfl
                           have qq310 := Tropic.spot_intro qq13 qq35 1 qq14 6299 rfl rfl
                           have qq311 := @Scale.R.mod G (qq3 ^ 8)
                           have qq312 := Tropic.Mag.rootMark qq13 (Scale.v G)
                           have qq326 := Tropic.checked qq13 qq35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6299 2)) 100) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 3))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 2)))) 100))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6299 3)) 100) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 6299 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 6299 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 5)))))))) 6299 rfl rfl
                           have qq328 := fun (qq1 : ¬qq7 ≤ qq10) => have qq173 := (fun (qq168 : qq169 = qq170) => have qq171 := (@Iff.mp (qq169 = qq170) (Tropic.Good qq13 false false qq29) (@Tropic.Op.eqSub qq13 _ qq28) qq168 :);
                             have qq172 := (@Iff.mpr (qq169 ≤ qq170) (Tropic.Good qq13 true true qq29) (@Tropic.Op.leSub qq13 _ qq28) (Tropic.Step.of_zero _ _ true qq171) :); (qq1 (Iff.mpr (@RTrop.le G qq7 qq10) qq172) :) :);
                             have qq174 := (Tropic.Op.impApp _ _ (@Scale.R.gap G qq7 qq10) (Iff.mpr (@Iff.refl _) qq173) :); have qq176 := (fun (qq167 : ¬Tropic.Cmp qq13 (Scale.v G) qq14 qq29) => @Iff.mp _ (¬¬Grow (Scale.v G) 1
                             (qq169 - qq170)) (@Iff.refl _) qq174 (@Iff.mpr _ _ (@Iff.refl _) qq167) :); have qq177 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq35 1 qq14 6299 rfl rfl) _ _
                             (Tropic.spot_intro qq13 qq35 18 qq29 6299 rfl rfl) (Classical.byContradiction qq176) qq20 (Tropic.Mag.rootMark qq13 (Scale.v G)) :); have qq196 := (fun (qq194 : Tropic.Good qq13 true true qq29) => qq1
                             (@Iff.mpr _ _ (@RTrop.le G qq7 qq10) (@Iff.mpr _ _ (@Tropic.Op.leSub qq13 _ qq28) qq194)) :); have qq201 := (fun (qq199 : Tropic.Good qq13 false false qq29) => have qq200 := (@Iff.mpr (qq169 ≤ qq170)
                             (Tropic.Good qq13 true true qq29) (@Tropic.Op.leSub qq13 _ qq28) (Tropic.Step.of_zero _ _ true qq199) :); (qq1 (Iff.mpr (@RTrop.le G qq7 qq10) qq200) :) :); have qq254 := (fun
                             (qq252 : ¬Tropic.Good qq13 true false qq29) => qq1 (@Iff.mpr _ _ (@RTrop.le G qq7 qq10) (@Iff.mpr _ _ (@Tropic.Op.leSub qq13 _ qq28) (@Tropic.Step.sign_cover qq13 qq29 qq252))) :);
                             have qq255 := (Tropic.Lin.ofGood _ _ _ qq28 _ _ _ (Tropic.spot_intro qq13 qq35 18 qq29 6299 rfl rfl) (Classical.byContradiction qq254) :); have qq317 := (fun (qq138 : Tropic.Promo qq13 true qq2 qq21) =>
                             have qq147 := (Tropic.Step.cmp_link _ qq39 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq138) qq129 :); have qq148 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro qq13 qq35 14 qq21 6299 rfl rfl) _ _
                             (Tropic.spot_intro qq13 qq35 20 qq30 6299 rfl rfl) _ rfl qq147 :); have qq149 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq148) :); have qq152 := (fun
                             (qq150 : Tropic.Good qq13 false false qq30) => Tropic.Step.cmp_link _ qq39 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq138) qq129 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link qq13 qq21 qq30 7 rfl) qq150) :);
                             have qq153 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq13 qq35 20 qq30 6299 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq35 21 _ 6299 rfl rfl) rfl qq152 :); have qq154 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _
                             (Tropic.Mag.negUnit _ _ _ qq153) :); have qq162 := (fun (qq160 : Tropic.Good qq13 false false (Tropic.Op.inv qq13 qq30)) => Tropic.Step.cmp_link _ qq39 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq138) qq129
                             (@Iff.mp _ _ (@Tropic.Step.pow_zero_link qq13 qq21 qq30 7 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good qq13 qq30 _ rfl _ _) qq160)) :); have qq163 := (Tropic.Step.prod_nz qq13 (Scale.R.val r)
                             (Tropic.Op.inv qq13 qq30) qq27 (Tropic.Op.divRow qq13 (Scale.R.val r) qq30) qq159 qq162 :); have qq164 := (Tropic.Mag.ofMul _ _ _ _ qq155 _ _ (@Tropic.spot_intro qq13 qq35 21 _ 6299 rfl rfl) _ _
                             (Tropic.spot_intro qq13 qq35 16 qq27 6299 rfl rfl) (Tropic.Op.divRow qq13 (Scale.R.val r) qq30) qq163 :); have qq165 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq164 :); have qq166 := (Tropic.Mag.plus _ _ _ _
                             (Tropic.Mag.plus _ _ _ _ qq146 _ qq149) _ (Tropic.Mag.plus _ _ _ _ qq154 _ qq165) :); have qq240 := (Tropic.Mag.plus _ _ _ _ qq154 _ (@Tropic.Mag.plus qq13 qq35 _ _ qq165 _ qq177) :);
                             have qq241 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq239 _ qq149) _ qq240 :); have qq292 := (fun (qq144 : Tropic.Promo qq13 true qq16 qq31) => have qq190 := (fun
                             (qq188 : ¬Tropic.Good qq13 true false qq34) => Tropic.Step.promo_sign _ _ _ _ qq144 (@Iff.mp _ _ (@Tropic.Step.pow_odd qq13 qq31 qq33 18 rfl _) (@Iff.mp _ _ (@Tropic.Step.inv_good qq13 qq33 qq34 rfl _ _)
                             (@Tropic.Step.sign_cover qq13 qq34 qq188))) :); have qq191 := (Tropic.Step.prod_sign qq13 (Scale.R.val r) qq34 qq28 (Tropic.Op.divRow qq13 (Scale.R.val r) qq33) false false (Classical.byContradiction qq187)
                             (Classical.byContradiction qq190) :); have qq192 := (Tropic.Lin.ofGood _ _ _ qq29 false _ _ (Tropic.spot_intro qq13 qq35 19 qq28 6299 rfl rfl) qq191 :); have qq198 := (fun
                             (qq179 : ¬Tropic.Cmp qq13 qq39 qq29 qq27) => have qq183 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq13 qq35 16 qq27 6299 rfl rfl) qq179 :); have qq184 := (Tropic.Lin.times _ _ _ _
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 16))) qq183 4 :); have qq193 := (Tropic.Lin.plus _ _ _ _ _ qq184 (Tropic.Pack.spot (Nat.pow 6299 19)) qq192 :); (Tropic.Lin.finish qq13 qq35 true qq29 true
                             (Tropic.Pack.spot (Nat.pow 6299 18)) (Tropic.spot_intro qq13 qq35 18 qq29 6299 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                             (Nat.pow 6299 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6299 16)) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 16)) (Tropic.Pack.spot
                             (Nat.pow 6299 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 18)) (Tropic.Pack.spot (Nat.pow 6299 19)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 17))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 16))) 4) (Tropic.Pack.spot (Nat.pow 6299 19))))
                             (Tropic.Lin.plus _ _ _ _ _ qq182 _ qq193) 0 (@Tropic.checked qq13 qq35 _ 6299 rfl rfl) qq196 :) :); have qq202 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq35 18 qq29 6299 rfl rfl) _ _
                             (Tropic.spot_intro qq13 qq35 16 qq27 6299 rfl rfl) (Classical.byContradiction qq198) qq201 (Tropic.Mag.twoMark qq13 (Scale.v G)) :); have qq203 := (Tropic.Mag.plus _ _ _ _ qq202 _
                             (@Tropic.Mag.times qq13 qq35 _ _ (@Tropic.Mag.weak qq13 qq35 _ qq39 qq2 _ (Tropic.spot_intro qq13 qq35 5 qq2 6299 rfl rfl) qq21 _ (Tropic.spot_intro qq13 qq35 14 qq21 6299 rfl rfl)
                             (Tropic.Step.promo_cmp _ _ _ _ qq138) qq129 (Tropic.Mag.twoMark qq13 (Scale.v G))) 8) :); have qq207 := (fun (qq145 : ¬Tropic.Cmp qq13 (Scale.v G) qq2 qq14) => have qq204 := (Tropic.Mag.plus _ _ _ _
                             (@Tropic.Mag.times qq13 qq35 _ _ (@Tropic.Mag.strong qq13 qq35 _ _ qq14 _ (Tropic.spot_intro qq13 qq35 1 qq14 6299 rfl rfl) qq2 _ (Tropic.spot_intro qq13 qq35 5 qq2 6299 rfl rfl) qq145 qq20) 7) _ qq203 :);
                             have qq205 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq177 _ qq178) _ qq204 :); have qq206 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq35 1 qq14 6299 rfl rfl) _ _
                             (Tropic.spot_intro qq13 qq35 5 qq2 6299 rfl rfl) qq145 qq20 _ (Tropic.Mag.plus _ _ _ _ qq166 _ qq205) (@Tropic.checked qq13 qq35 _ 6299 rfl rfl) :); (Tropic.Mag.finish _ _ qq206 :) :);
                             have qq208 := (Tropic.Op.impApp _ _ (@Scale.res_approx G qq2) (Classical.byContradiction qq207) :); have qq209 := (@Iff.mp _ (¬Tropic.Cmp qq13 (Scale.v G) qq14 qq22) (@Iff.refl _) qq208 :);
                             have qq214 := (Tropic.Step.cmp_link _ qq39 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq144) qq19 :); have qq215 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro qq13 qq35 24 qq31 6299 rfl rfl) _ _
                             (Tropic.spot_intro qq13 qq35 25 qq33 6299 rfl rfl) _ rfl qq214 :); have qq218 := (fun (qq216 : Tropic.Good qq13 false false qq33) => Tropic.Step.cmp_link _ qq39 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq144) qq19
                             (@Iff.mp _ _ (@Tropic.Step.pow_zero_link qq13 qq31 qq33 36 rfl) qq216) :); have qq219 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq13 qq35 25 qq33 6299 rfl rfl) _ _
                             (Tropic.spot_intro qq13 qq35 26 qq34 6299 rfl rfl) rfl qq218 :); have qq220 := (Tropic.Mag.ofUnit _ _ qq42 _ qq215 :); have qq221 := (Tropic.Mag.ofUnit _ _ qq42 _ qq219 :); have qq222 := (Tropic.Mag.plus _ _ _ _
                             (@Tropic.Mag.ofUnit qq13 qq35 qq42 _ qq164) _ (Tropic.Mag.plus _ _ _ _ qq220 _ qq221) :); have qq223 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq13 qq35 qq42 _ (@Tropic.Mag.times qq13 qq35 qq42 _ qq49 763) _
                             (@Tropic.Mag.plus qq13 qq35 qq42 _ (@Tropic.Mag.ofUnit qq13 qq35 qq42 _ (Tropic.Mag.negUnit _ _ _ qq148)) _ (@Tropic.Mag.ofUnit qq13 qq35 qq42 _ (Tropic.Mag.negUnit _ _ _ qq153)))) _ qq222 :); have qq226 := (fun
                             (qq224 : Tropic.Good qq13 false false qq34) => Tropic.Step.cmp_link _ qq39 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq144) qq19 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link qq13 qq31 qq33 36 rfl) (@Iff.mp _ _
                             (@Tropic.Step.inv_good qq13 qq33 qq34 rfl _ _) qq224)) :); have qq227 := (Tropic.Step.prod_nz qq13 (Scale.R.val r) qq34 qq28 (Tropic.Op.divRow qq13 (Scale.R.val r) qq33) qq159 qq226 :);
                             have qq228 := (Tropic.Mag.ofMul _ _ _ _ qq155 _ _ (Tropic.spot_intro qq13 qq35 26 qq34 6299 rfl rfl) _ _ (Tropic.spot_intro qq13 qq35 19 qq28 6299 rfl rfl) (Tropic.Op.divRow qq13 (Scale.R.val r) qq33) qq227 :);
                             have qq229 := (Tropic.Mag.ofUnit _ _ qq42 _ (Tropic.Mag.negUnit _ _ _ qq228) :); have qq243 := (fun (qq235 : ¬Tropic.Cmp qq13 (Scale.v G) qq8 qq14) => have qq237 := (Tropic.Mag.plus _ _ _ _
                             (@Tropic.Mag.times qq13 qq35 _ _ (@Tropic.Mag.strong qq13 qq35 _ _ qq14 _ (Tropic.spot_intro qq13 qq35 1 qq14 6299 rfl rfl) qq8 _ (Tropic.spot_intro qq13 qq35 3 qq8 6299 rfl rfl) qq235 qq20) 799) _
                             (Tropic.Mag.times _ _ _ _ qq236 8) :); have qq238 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq178 _ qq237) _ (@Tropic.Mag.plus qq13 qq35 _ _ (@Tropic.Mag.times qq13 qq35 _ _
                             (@Tropic.Mag.weak qq13 qq35 _ qq39 qq24 _ (Tropic.spot_intro qq13 qq35 4 qq24 6299 rfl rfl) qq2 _ (Tropic.spot_intro qq13 qq35 5 qq2 6299 rfl rfl) (Classical.byContradiction qq120) qq123 (Tropic.Mag.twoMark qq13
                             (Scale.v G))) 8) _ qq203) :); have qq242 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq35 1 qq14 6299 rfl rfl) _ _ (Tropic.spot_intro qq13 qq35 3 qq8 6299 rfl rfl) qq235 qq20 _
                             (Tropic.Mag.plus _ _ _ _ qq241 _ qq238) (@Tropic.checked qq13 qq35 _ 6299 rfl rfl) :); (Tropic.Mag.finish _ _ qq242 :) :); have qq244 := (Tropic.Op.impApp _ _ (@Scale.res_approx G qq8)
                             (Classical.byContradiction qq243) :); have qq245 := (@Iff.mp _ (¬Tropic.Cmp qq13 (Scale.v G) qq14 qq32) (@Iff.refl _) qq244 :); have qq247 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq13 qq35 _ _
                             (@Tropic.Mag.times qq13 qq35 _ _ qq37 37) _ (@Tropic.Mag.plus qq13 qq35 _ _ qq149 _ qq154)) _ (@Tropic.Mag.plus qq13 qq35 _ _ (@Tropic.Mag.plus qq13 qq35 _ _ qq165 _ (@Tropic.Mag.ofUnit qq13 qq35 _ _ qq215)) _
                             (@Tropic.Mag.plus qq13 qq35 _ _ (@Tropic.Mag.ofUnit qq13 qq35 _ _ qq219) _ (@Tropic.Mag.ofUnit qq13 qq35 _ _ (Tropic.Mag.negUnit _ _ _ qq228)))) :); have qq260 := (fun
                             (qq258 : Tropic.Good qq13 true true qq28) => Tropic.Step.prod_nz qq13 (Scale.R.val r) qq34 qq28 (Tropic.Op.divRow qq13 (Scale.R.val r) qq33) qq159 qq226 (Tropic.Step.sign_zero _ _ qq191 qq258) :);
                             have qq262 := (fun (qq249 : ¬Tropic.Cmp qq13 qq39 qq28 qq27) => have qq250 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq13 qq35 16 qq27 6299 rfl rfl) qq249 :);
                             have qq251 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 16))) qq250 4 :); have qq256 := (Tropic.Lin.plus _ _ _ _ _ qq251 (Tropic.Pack.spot (Nat.pow 6299 18)) qq255 :);
                             have qq257 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq13 qq35 _ qq28 _ (Tropic.Lin.rzPlus _ _ _ qq180 _ qq181)) _ qq256 :); (Tropic.Lin.finish qq13 qq35 true qq28 true (Tropic.Pack.spot
                             (Nat.pow 6299 19)) (Tropic.spot_intro qq13 qq35 19 qq28 6299 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6299 15)) 1)
                             (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6299 16)) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 16)) (Tropic.Pack.spot (Nat.pow 6299 15)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 18)) (Tropic.Pack.spot (Nat.pow 6299 19))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 6299 17))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 16))) 4) (Tropic.Pack.spot (Nat.pow 6299 18)))) qq257 0
                             (@Tropic.checked qq13 qq35 _ 6299 rfl rfl) qq260 :) :); have qq263 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq35 19 qq28 6299 rfl rfl) _ _ (Tropic.spot_intro qq13 qq35 16 qq27 6299 rfl rfl)
                             (Classical.byContradiction qq262) qq227 (Tropic.Mag.twoMark qq13 (Scale.v G)) :); have qq264 := (Tropic.Mag.plus _ _ _ _ qq263 _ (@Tropic.Mag.times qq13 qq35 _ _ (@Tropic.Mag.weak qq13 qq35 _ qq39 qq2 _
                             (Tropic.spot_intro qq13 qq35 5 qq2 6299 rfl rfl) qq21 _ (Tropic.spot_intro qq13 qq35 14 qq21 6299 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq138) qq129 (Tropic.Mag.twoMark qq13 (Scale.v G))) 8) :);
                             have qq268 := (fun (qq234 : Tropic.Promo qq13 false qq31 qq32) => have qq246 := (Tropic.Step.cmp_link _ qq39 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq234) qq214 :); have qq248 := (Tropic.Mag.plus _ _ _ _
                             (@Tropic.Mag.plus qq13 qq35 _ _ (@Tropic.Mag.times qq13 qq35 _ _ (@Tropic.Mag.strong qq13 qq35 _ _ qq32 _ (Tropic.spot_intro qq13 qq35 23 qq32 6299 rfl rfl) qq14 _
                             (Tropic.spot_intro qq13 qq35 1 qq14 6299 rfl rfl) qq245 qq246) 36) _ (@Tropic.Mag.times qq13 qq35 _ _ (@Tropic.Mag.scaleLB qq13 qq35 _ qq8 _ (Tropic.spot_intro qq13 qq35 2 qq23 6299 rfl rfl)) 800)) _
                             (@Tropic.Mag.plus qq13 qq35 _ _ (@Tropic.Mag.times qq13 qq35 _ _ qq87 800) _ (Tropic.Mag.times _ _ _ _ qq236 8)) :); have qq265 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq13 qq35 _ _
                             (@Tropic.Mag.times qq13 qq35 _ _ (@Tropic.Mag.weak qq13 qq35 _ qq39 qq31 _ (Tropic.spot_intro qq13 qq35 24 qq31 6299 rfl rfl) qq32 _ (Tropic.spot_intro qq13 qq35 23 qq32 6299 rfl rfl)
                             (Tropic.Step.promo_cmp _ _ _ _ qq234) qq214 (Tropic.Mag.twoMark qq13 (Scale.v G))) 37) _ (@Tropic.Mag.times qq13 qq35 _ _ (@Tropic.Mag.weak qq13 qq35 _ qq39 qq24 _
                             (Tropic.spot_intro qq13 qq35 4 qq24 6299 rfl rfl) qq2 _ (Tropic.spot_intro qq13 qq35 5 qq2 6299 rfl rfl) (Classical.byContradiction qq120) qq123 (Tropic.Mag.twoMark qq13 (Scale.v G))) 8)) _ qq264 :);
                             have qq266 := (Tropic.Mag.plus _ _ _ _ qq247 _ (Tropic.Mag.plus _ _ _ _ qq248 _ qq265) :); have qq267 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq35 23 qq32 6299 rfl rfl) _ _
                             (Tropic.spot_intro qq13 qq35 1 qq14 6299 rfl rfl) qq245 qq246 _ qq266 (@Tropic.checked qq13 qq35 _ 6299 rfl rfl) :); (Tropic.Mag.finish _ _ qq267 :) :); have qq269 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                             (Tropic.spot_intro qq13 qq35 23 qq32 6299 rfl rfl) qq268 :); have qq273 := (fun (qq232 : ¬Tropic.Cmp qq13 qq39 qq31 qq8) => have qq233 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                             (Tropic.spot_intro qq13 qq35 3 qq8 6299 rfl rfl) qq232 :); have qq270 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 3))) qq233 (Tropic.Pack.spot (Nat.pow 6299 23)) qq269 :);
                             have qq271 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq13 qq35 _ qq31 _ (@Tropic.Lin.rzNeg qq13 qq35 _ qq142)) _ qq270 :); (Tropic.Lin.finish qq13 qq35 true qq31 true (Tropic.Pack.spot (Nat.pow 6299 24))
                             (Tropic.spot_intro qq13 qq35 24 qq31 6299 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 23)) (Tropic.Pack.spot (Nat.pow 6299 24)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 3))) (Tropic.Pack.spot (Nat.pow 6299 23)))) qq271 0
                             (@Tropic.checked qq13 qq35 _ 6299 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ qq144) :) :); have qq274 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq35 24 qq31 6299 rfl rfl) _ _
                             (Tropic.spot_intro qq13 qq35 3 qq8 6299 rfl rfl) (Classical.byContradiction qq273) qq214 (Tropic.Mag.twoMark qq13 qq42) :); have qq275 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq13 qq35 qq42 _
                             (@Tropic.Mag.weak qq13 qq35 qq42 qq39 qq16 _ (Tropic.spot_intro qq13 qq35 8 qq16 6299 rfl rfl) qq31 _ (Tropic.spot_intro qq13 qq35 24 qq31 6299 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq144) qq19
                             (@Tropic.Mag.twoMark qq13 qq42)) 763) _ (Tropic.Mag.times _ _ _ _ qq274 800) :); have qq276 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq35 19 qq28 6299 rfl rfl) _ _
                             (Tropic.spot_intro qq13 qq35 16 qq27 6299 rfl rfl) (Classical.byContradiction qq262) qq227 (Tropic.Mag.twoMark qq13 qq42) :); have qq280 := (fun (qq213 : Tropic.Promo qq13 true qq24 qq21) =>
                             have qq277 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq13 qq35 qq42 _ (@Tropic.Mag.weak qq13 qq35 qq42 qq39 qq24 _ (Tropic.spot_intro qq13 qq35 4 qq24 6299 rfl rfl) qq21 _
                             (Tropic.spot_intro qq13 qq35 14 qq21 6299 rfl rfl) (@Tropic.Step.promo_cmp qq13 qq24 qq21 _ qq213) qq123 (Tropic.Mag.twoMark qq13 qq42)) 8) _ qq276 :); have qq278 := (Tropic.Mag.plus _ _ _ _
                             (Tropic.Mag.plus _ _ _ _ qq229 _ qq231) _ (Tropic.Mag.plus _ _ _ _ qq275 _ qq277) :); have qq279 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq35 1 qq14 6299 rfl rfl) _ _
                             (Tropic.spot_intro qq13 qq35 8 qq16 6299 rfl rfl) qq43 qq20 _ (Tropic.Mag.plus _ _ _ _ qq223 _ qq278) (@Tropic.checked qq13 qq35 _ 6299 rfl rfl) :); (Tropic.Mag.finish _ _ qq279 :) :);
                             have qq281 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq35 14 qq21 6299 rfl rfl) qq280 :); have qq282 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq24 _ qq212) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 6299 14))) qq281 :); have qq286 := (fun (qq210 : ¬Tropic.Promo qq13 true qq24 qq22) => have qq283 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                             (Tropic.spot_intro qq13 qq35 0 qq22 6299 rfl rfl) qq210 :); have qq284 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 0))) qq283 (Tropic.Pack.spot (Nat.pow 6299 6))
                             (Tropic.Lin.ofGood _ _ _ qq24 _ _ _ qq106 qq114) :); (Tropic.Lin.finish qq13 qq35 true qq24 true (Tropic.Pack.spot (Nat.pow 6299 4)) (Tropic.spot_intro qq13 qq35 4 qq24 6299 rfl rfl) (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 0)) (Tropic.Pack.spot (Nat.pow 6299 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 5))))
                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 6)) (Tropic.Pack.spot (Nat.pow 6299 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 5)))))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 6299 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 0))) (Tropic.Pack.spot (Nat.pow 6299 6)))) (Tropic.Lin.plus _ _ _ _ _ qq282 _ qq284) 0
                             (@Tropic.checked qq13 qq35 _ 6299 rfl rfl) qq118 :) :); have qq287 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq286) :); have qq290 := (Tropic.Mag.plus _ _ _ _ qq289 _
                             (@Tropic.Mag.plus qq13 qq35 _ _ (@Tropic.Mag.times qq13 qq35 _ _ qq87 100) _ (@Tropic.Mag.plus qq13 qq35 _ _ qq236 _ (@Tropic.Mag.weak qq13 qq35 _ qq39 qq24 _
                             (Tropic.spot_intro qq13 qq35 4 qq24 6299 rfl rfl) qq22 _ (Tropic.spot_intro qq13 qq35 0 qq22 6299 rfl rfl) qq287 qq123 (Tropic.Mag.twoMark qq13 (Scale.v G))))) :); have qq291 := (Tropic.Mag.forceOut _ _ _ _ _ _
                             (Tropic.spot_intro qq13 qq35 0 qq22 6299 rfl rfl) _ _ (Tropic.spot_intro qq13 qq35 1 qq14 6299 rfl rfl) qq209 (Tropic.Step.cmp_link _ qq39 _ _ qq287 qq123) _ qq290 (@Tropic.checked qq13 qq35 _ 6299 rfl rfl) :);
                             (Tropic.Mag.finish _ _ qq291 :) :); have qq293 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq35 24 qq31 6299 rfl rfl) qq292 :); have qq294 := (Tropic.Lin.plus _ _ _ _ _
                             (Tropic.Lin.ofZero _ _ true qq16 _ qq143) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 24))) qq293 :); have qq298 := (fun (qq141 : ¬Tropic.Promo qq13 true qq16 qq32) =>
                             have qq295 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq35 23 qq32 6299 rfl rfl) qq141 :); have qq296 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 23))) qq295
                             (Tropic.Pack.spot (Nat.pow 6299 7)) (Tropic.Lin.ofGood _ _ _ qq16 _ _ _ qq91 qq92) :); (Tropic.Lin.finish qq13 qq35 true qq16 true (Tropic.Pack.spot (Nat.pow 6299 8))
                             (Tropic.spot_intro qq13 qq35 8 qq16 6299 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 23)) (Tropic.Pack.spot
                             (Nat.pow 6299 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 7)) (Tropic.Pack.spot (Nat.pow 6299 8)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 3)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 24)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 23))) (Tropic.Pack.spot
                             (Nat.pow 6299 7)))) (Tropic.Lin.plus _ _ _ _ _ qq294 _ qq296) 0 (@Tropic.checked qq13 qq35 _ 6299 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq13 qq17 qq16) (@And.left _ _ (@Slack_growth _))) :) :);
                             have qq299 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq298) :); have qq301 := (Tropic.Mag.weak _ _ _ qq39 _ _ (Tropic.spot_intro qq13 qq35 8 qq16 6299 rfl rfl) _ _
                             (Tropic.spot_intro qq13 qq35 23 qq32 6299 rfl rfl) qq299 qq19 (Tropic.Mag.twoMark qq13 (Scale.v G)) :); have qq302 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq13 qq35 _ qq39 _ _
                             (@Tropic.spot_intro qq13 qq35 13 _ 6299 rfl rfl) qq16 _ (Tropic.spot_intro qq13 qq35 8 qq16 6299 rfl rfl) (@Tropic.Step.cost_ub qq13 qq16 qq51) (@Tropic.Step.cmp_link qq13 qq39 qq16 _
                             (@Tropic.Step.cost_lb qq13 qq16) qq19) (Tropic.Mag.twoMark qq13 (Scale.v G))) _ qq301 :); have qq303 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq37 _ qq300) _ qq302 :); have qq305 := (fun
                             (qq140 : ¬Tropic.Cmp qq13 (Scale.v G) qq14 qq32) => have qq304 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq35 23 qq32 6299 rfl rfl) _ _ (Tropic.spot_intro qq13 qq35 1 qq14 6299 rfl rfl) qq140
                             (Tropic.Step.cmp_link _ qq39 _ _ qq299 qq19) _ qq303 (@Tropic.checked qq13 qq35 _ 6299 rfl rfl) :); (Tropic.Mag.finish _ _ qq304 :) :); have qq307 := (fun (qq139 : Tropic.Cmp qq13 (Scale.v G) qq8 qq14) =>
                             @Iff.mp _ (¬Tropic.Cmp qq13 (Scale.v G) qq14 qq32) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G qq8) qq139) (Classical.byContradiction qq305) :);
                             have qq313 := (Tropic.Mag.weak _ _ _ _ _ _ qq309 _ _ qq310 qq311 qq152 qq312 :); have qq314 := (Tropic.Mag.plus _ _ _ _ qq308 _ (Tropic.Mag.plus _ _ _ _ qq149 _ qq313) :); have qq315 := (Tropic.Mag.plus _ _ _ _
                             (@Tropic.Mag.plus qq13 qq35 _ _ (@Tropic.Mag.times qq13 qq35 _ _ (@Tropic.Mag.strong qq13 qq35 _ _ qq14 _ qq310 qq8 _ (Tropic.spot_intro qq13 qq35 3 qq8 6299 rfl rfl) qq307 qq20) 799) _
                             (Tropic.Mag.times _ _ _ _ qq236 8)) _ (@Tropic.Mag.plus qq13 qq35 _ _ (@Tropic.Mag.times qq13 qq35 _ _ (@Tropic.Mag.weak qq13 qq35 _ qq39 qq24 _ (Tropic.spot_intro qq13 qq35 4 qq24 6299 rfl rfl) qq2 _
                             (Tropic.spot_intro qq13 qq35 5 qq2 6299 rfl rfl) (Classical.byContradiction qq120) qq123 (Tropic.Mag.twoMark qq13 (Scale.v G))) 8) _ (@Tropic.Mag.times qq13 qq35 _ _ (@Tropic.Mag.weak qq13 qq35 _ qq39 qq2 _
                             (Tropic.spot_intro qq13 qq35 5 qq2 6299 rfl rfl) qq21 _ (Tropic.spot_intro qq13 qq35 14 qq21 6299 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq138) qq129 (Tropic.Mag.twoMark qq13 (Scale.v G))) 8)) :);
                             have qq316 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq35 1 qq14 6299 rfl rfl) _ _ (Tropic.spot_intro qq13 qq35 3 qq8 6299 rfl rfl) qq307 qq20 _ (Tropic.Mag.plus _ _ _ _ qq314 _ qq315)
                             (@Tropic.checked qq13 qq35 _ 6299 rfl rfl) :); (Tropic.Mag.finish _ _ qq316 :) :); have qq318 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq35 14 qq21 6299 rfl rfl) qq317 :); have qq323 := (fun
                             (qq137 : ¬Tropic.Promo qq13 true qq2 qq22) => have qq319 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq35 0 qq22 6299 rfl rfl) qq137 :); have qq320 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 6299 14))) qq318 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 0))) qq319 :); have qq321 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq13 qq35 _ qq2 _
                             (@Tropic.Lin.radd qq13 qq35 qq22 _ (@Tropic.spot_intro qq13 qq35 0 qq22 6299 rfl rfl) qq21 _ (@Tropic.spot_intro qq13 qq35 14 qq21 6299 rfl rfl) qq2 _ (Tropic.spot_intro qq13 qq35 5 qq2 6299 rfl rfl)
                             (@Tropic.Op.subRow qq13 qq2 qq21))) _ qq320 :); (Tropic.Lin.finish qq13 qq35 true qq2 true (Tropic.Pack.spot (Nat.pow 6299 5)) (Tropic.spot_intro qq13 qq35 5 qq2 6299 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6299 0)) (Tropic.Pack.spot (Nat.pow 6299 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 6299 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6299 0))))) qq321 0 (@Tropic.checked qq13 qq35 _ 6299 rfl rfl) qq126 :) :); have qq324 := (Tropic.Step.promo_cmp _ _ _ _
                             (Classical.byContradiction qq323) :); have qq325 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq13 qq35 _ _ qq37 _ (@Tropic.Mag.plus qq13 qq35 _ _ (Tropic.Mag.times _ _ _ _ qq288 100) _
                             (@Tropic.Mag.times qq13 qq35 _ _ qq87 100))) _ (@Tropic.Mag.plus qq13 qq35 _ _ qq236 _ (@Tropic.Mag.plus qq13 qq35 _ _ (@Tropic.Mag.weak qq13 qq35 _ qq39 qq24 _
                             (Tropic.spot_intro qq13 qq35 4 qq24 6299 rfl rfl) qq2 _ (Tropic.spot_intro qq13 qq35 5 qq2 6299 rfl rfl) (Classical.byContradiction qq120) qq123 (Tropic.Mag.twoMark qq13 (Scale.v G))) _
                             (@Tropic.Mag.weak qq13 qq35 _ qq39 qq2 _ (Tropic.spot_intro qq13 qq35 5 qq2 6299 rfl rfl) qq22 _ (Tropic.spot_intro qq13 qq35 0 qq22 6299 rfl rfl) qq324 qq129 (Tropic.Mag.twoMark qq13 (Scale.v G))))) :);
                             have qq327 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq35 0 qq22 6299 rfl rfl) _ _ qq310 qq136 (Tropic.Step.cmp_link _ qq39 _ _ qq324 qq129) _ qq325 qq326 :); (Tropic.Mag.finish _ _ qq327 :)
                           exact Classical.byContradiction qq328))
  refine (sub_le_iff_le_add.mp (abs_le.mp
    (p.pair S (himage q S) (ren q) m.sewFocus.compatible)).2).trans
      (add_le_add_right ?_ _)
  (suffices qqq0 : ∀ (i : NSA.Obj.El Time), (ravg fun w => ravg fun b => d2 (shortRead Y S i w b) fun z => shortRead Y (himage q S) i w b (HEquiv.eval (act (ren q)) z)) ≤ 3 * dust r from (by
      set_option backward.isDefEq.respectTransparency false in
      let qq4 : (Space.{1}) := internalSpace Dyn
      have qq7 := @instAirProdObj _ _ (@instAirOfSmallRoot _ instSmallRootSize) (@instAirOfSmallRoot _ instSmallRootSize)
      have qq8 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ instSmallRootTime qq7)
      have qq12 := @instHFiniteProdObj _ _ (instHFiniteHFin (short + 1)) (instHFiniteHFin (short + 1))
      have qq13 := @instHFiniteArr _ _ (instHFiniteHFin rounds) qq12
      have qq17 := @instNonemptyElProdObj _ _ instNonemptyElSize instNonemptyElSize
      have qq26 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
      have qq27 := @instAirArrOfSmallRoot _ _ instSmallRootTime (@instAirOfSmallRoot _ qq26)
      have qq31 := @instHFiniteArr _ _ (instHFiniteHFin rounds) (@instHFiniteFixedOfFinite _ Bool.instFinite)
      have qq45 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
      have qq46 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ qq26)
      have qq47 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ qq45 qq46)
      have qq51 := @instNonemptyElProdObj _ _ (@tape_nonempty Col Row) (@tape_nonempty Col Row)
      have qq76 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
      let qq84 := Space.witness qq4
      have qq85 := @testable_prod _ _ qq47 qq47
      have qq88 := @packet_nonempty (HFin rounds)
      have qq90 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El Time) (qq3 : Plot qq2) => have qq5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Stream qq1 :); have qq9 := (plot_proof (fun
        (qq6 : NSA.Obj.El qq1.obj) => qq8) :); have qq10 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G qq1) qq5) (fun (qq6 : NSA.Obj.El qq1.obj) => qq8) qq9 :); have qq14 := (plot_proof (fun (qq11 : NSA.Obj.El qq1.obj) =>
        qq13) :); have qq15 := (@Plot.app _ _ _ _ _ _ _ _ qq10 (fun (qq11 : NSA.Obj.El qq1.obj) => qq13) qq14 :); have qq18 := (fun (qq16 : NSA.Obj.El qq1.obj) => @instNonemptyElArr (HFin rounds) _ qq17 :);
        have qq19 := (@Plot.app _ _ _ _ _ _ _ _ qq15 qq18 (plot_proof qq18) :); have qq87 := (fun (qq20 : Probe) (qq21 : NSA.Obj.El (Arr qq20.obj qq1.obj)) (qq22 : NSA.Obj.El qq20.obj → NSA.Obj.El Stream) (qq23 : Plot qq22) =>
        have qq24 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip qq20 :); have qq28 := (fun (qq25 : NSA.Obj.El qq20.obj) => @instTestableOfAir _ qq27 :); have qq29 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
        (@legal_ravg.{0} G qq20) qq24) qq28 (plot_proof qq28) :); have qq32 := (plot_proof (fun (qq30 : NSA.Obj.El qq20.obj) => qq31) :); have qq33 := (@Plot.app _ _ _ _ _ _ _ _ qq29 (fun (qq30 : NSA.Obj.El qq20.obj) => qq31) qq32 :);
        have qq35 := (fun (qq34 : NSA.Obj.El qq20.obj) => @packet_nonempty (HFin rounds) :); have qq36 := (@Plot.app _ _ _ _ _ _ _ _ qq33 qq35 (plot_proof qq35) :); have qq83 := (fun (qq37 : Probe) (qq38 : NSA.Obj.El
        (Arr qq37.obj qq20.obj)) (qq39 : NSA.Obj.El qq37.obj → NSA.Obj.El Flip) (qq40 : Plot qq39) => have qq41 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq37 :); have qq42 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (GermKit.U.standard Type)) World qq37 :); have qq43 := (Plot.app (Plot.app (@legal_d2 G κ C qq37) qq41) qq42 :); have qq48 := (fun (qq44 : NSA.Obj.El qq37.obj) => @testable_prod _ _ qq47 qq47 :);
        have qq49 := (@Plot.app _ _ _ _ _ _ _ _ qq43 qq48 (plot_proof qq48) :); have qq52 := (plot_proof (fun (qq50 : NSA.Obj.El qq37.obj) => qq51) :); have qq53 := (@Plot.app _ _ _ _ _ _ _ _ qq49 (fun (qq50 : NSA.Obj.El qq37.obj) =>
        qq51) qq52 :); have qq54 := (Plot.app (Plot.app (@legal_shortRead G κ C qq37) qq41) (ly qq37) :); have qq55 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) S qq37 :); have qq56 := (Plot.app
        (@legal_ieval_const qq37.obj qq20.obj qq38 qq37) (plot_id qq37) :); have qq57 := (Plot.app (@legal_ieval_const qq20.obj qq1.obj qq21 qq37) qq56 :); have qq58 := (Plot.app (Plot.app qq54 qq55) (Plot.app
        (Plot.asLegal qq3 qq37) qq57) :); have qq59 := (Plot.app qq58 (Plot.app (Plot.asLegal qq23 qq37) qq56) :); have qq80 := (fun (qq60 : Probe) (qq61 : NSA.Obj.El (Arr qq60.obj qq37.obj)) (qq62 : NSA.Obj.El qq60.obj → NSA.Obj.El World)
        (qq63 : Plot qq62) => have qq64 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq60 :); have qq65 := (Plot.app (Plot.app (@legal_shortRead G κ C qq60) qq64) (ly qq60) :); have qq66 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (HFinset Col)) (himage q S) qq60 :); have qq67 := (Plot.app (@legal_ieval_const qq60.obj qq37.obj qq61 qq60) (plot_id qq60) :); have qq68 := (Plot.app (@legal_ieval_const qq37.obj qq20.obj qq38 qq60) qq67 :); have qq69 := (Plot.app
        (@legal_ieval_const qq20.obj qq1.obj qq21 qq60) qq68 :); have qq70 := (Plot.app (Plot.app qq65 qq66) (Plot.app (Plot.asLegal qq3 qq60) qq69) :); have qq71 := (Plot.app qq70 (Plot.app (Plot.asLegal qq23 qq60) qq68) :);
        have qq72 := (Plot.app qq71 (Plot.app (Plot.asLegal qq40 qq60) qq67) :); have qq75 := (fun (qq73 : NSA.Obj.El qq60.obj) => @HEquiv.eval._proof_1 World World (act (ren q)) (qq62 qq73) :); have qq77 := (@legal_auto _ _ _ qq76
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv World World) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) (GermKit.U.standard Type) Transfer.Prog.empty World) World) (act (ren q))) qq60 :); have qq78 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) qq77 qq63 :); (@Plot.app _ _ _ _ _ _ _ _ qq72 (fun i => HEquiv.eval (act (ren q))
        (qq62 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq75 qq78) :) :); have qq81 := (@plot_fun qq37 (fun i => NSA.Obj.El World) (fun i x => Obj.Flag V) qq4 (Flag.space C) (fun i => instLawElInternalSpaceDyn World) (fun i x =>
        Flag.instLawSpace) (fun i z => shortRead Y (himage q S) (qq2 (ieval qq21 (ieval qq38 i))) (qq22 (ieval qq38 i)) (qq39 i) (HEquiv.eval (act (ren q)) z)) qq80 :); (Plot.app (Plot.app qq53 (Plot.app qq59 qq40)) qq81 :) :);
        have qq86 := (@plot_fun qq20 (fun i => NSA.Obj.El Flip) (fun i x => Scale.R G) qq4 qq84 (fun i => instLawElInternalSpaceDyn Flip) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => d2 (shortRead Y S (qq2
        (ieval qq21 i)) (qq22 i) b) fun z => shortRead Y (himage q S) (qq2 (ieval qq21 i)) (qq22 i) b (HEquiv.eval (act (ren q)) z)) qq83 :); (Plot.app qq36 qq86 :) :); have qq89 := (@plot_fun qq1 (fun i => NSA.Obj.El Stream) (fun i x =>
        Scale.R G) qq4 qq84 (fun i => instLawElInternalSpaceDyn Stream) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i w => ravg fun b => d2 (shortRead Y S (qq2 i) w b) fun z => shortRead Y (himage q S) (qq2 i) w b (HEquiv.eval
        (act (ren q)) z)) qq87 :); (Plot.app qq19 qq89 :)
      have qq91 := @instNonemptyElArr (HFin rounds) _ qq17
      have qq92 := @legal_fun (NSA.Obj.El Time) (fun x => Scale.R G) qq4 qq84 (instLawElInternalSpaceDyn Time) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun w => ravg fun b => d2 (shortRead Y S i w b) fun z =>
        shortRead Y (himage q S) i w b (HEquiv.eval (act (ren q)) z)) qq90
      have qq93 := instHFiniteHFin rounds
      have qq94 := @instTestableOfAir _ (@instAirOfSmallRoot _ instSmallRootTime)
      have qq95 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif Time)) qq94
      have qq96 := @instModMassMeasure Time G (HDist.unif Time)
      have qq97 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Time) ravg (instSummatorRElReval (HDist.measure (HDist.unif Time))) (fun i => ravg fun w => ravg fun b => d2 (shortRead Y S i w b) fun z => shortRead Y
        (himage q S) i w b (HEquiv.eval (act (ren q)) z)) qq92
      have qq98 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
      have qq99 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ qq95) (3 * dust r) rfl
      have qq100 := @instSupportSupp Time (HDist.measure (HDist.unif Time))
      have qq101 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq95 qq96 _ qq100
      have qq102 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ qq97 qq99 True.intro qqq0)); intro i; 
                      (suffices qqq0 : ∀ (i_1 : NSA.Obj.El Stream), (ravg fun b => d2 (shortRead Y S i i_1 b) fun z => shortRead Y (himage q S) i i_1 b (HEquiv.eval (act (ren q)) z)) ≤ 3 * dust r from (by
                          set_option backward.isDefEq.respectTransparency false in
                          let qq4 : (Space.{1}) := internalSpace Dyn
                          have qq7 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                          have qq8 := @instAirArrOfSmallRoot _ _ instSmallRootTime (@instAirOfSmallRoot _ qq7)
                          have qq12 := @instHFiniteArr _ _ (instHFiniteHFin rounds) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                          have qq26 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                          have qq27 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ qq7)
                          have qq28 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ qq26 qq27)
                          have qq32 := @instNonemptyElProdObj _ _ (@tape_nonempty Col Row) (@tape_nonempty Col Row)
                          have qq55 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
                          have qq63 := @testable_prod _ _ qq28 qq28
                          have qq65 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El Stream) (qq3 : Plot qq2) => have qq5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip qq1 :); have qq9 := (fun
                            (qq6 : NSA.Obj.El qq1.obj) => @instTestableOfAir _ qq8 :); have qq10 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G qq1) qq5) qq9 (plot_proof qq9) :); have qq13 := (plot_proof (fun
                            (qq11 : NSA.Obj.El qq1.obj) => qq12) :); have qq14 := (@Plot.app _ _ _ _ _ _ _ _ qq10 (fun (qq11 : NSA.Obj.El qq1.obj) => qq12) qq13 :); have qq16 := (fun (qq15 : NSA.Obj.El qq1.obj) => @packet_nonempty
                            (HFin rounds) :); have qq17 := (@Plot.app _ _ _ _ _ _ _ _ qq14 qq16 (plot_proof qq16) :); have qq62 := (fun (qq18 : Probe) (qq19 : NSA.Obj.El (Arr qq18.obj qq1.obj)) (qq20 : NSA.Obj.El qq18.obj → NSA.Obj.El Flip)
                            (qq21 : Plot qq20) => have qq22 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq18 :); have qq23 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) World qq18 :); have qq24 := (Plot.app
                            (Plot.app (@legal_d2 G κ C qq18) qq22) qq23 :); have qq29 := (fun (qq25 : NSA.Obj.El qq18.obj) => @testable_prod _ _ qq28 qq28 :); have qq30 := (@Plot.app _ _ _ _ _ _ _ _ qq24 qq29 (plot_proof qq29) :);
                            have qq33 := (plot_proof (fun (qq31 : NSA.Obj.El qq18.obj) => qq32) :); have qq34 := (@Plot.app _ _ _ _ _ _ _ _ qq30 (fun (qq31 : NSA.Obj.El qq18.obj) => qq32) qq33 :); have qq35 := (Plot.app (Plot.app
                            (@legal_shortRead G κ C qq18) qq22) (ly qq18) :); have qq36 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) S qq18 :); have qq37 := (@legal_auto _ _ _ (NSA.instAllLegalEl Time) i qq18 :); have qq38 := (Plot.app
                            (@legal_ieval_const qq18.obj qq1.obj qq19 qq18) (plot_id qq18) :); have qq39 := (Plot.app (Plot.app (Plot.app qq35 qq36) qq37) (Plot.app (Plot.asLegal qq3 qq18) qq38) :); have qq59 := (fun (qq40 : Probe)
                            (qq41 : NSA.Obj.El (Arr qq40.obj qq18.obj)) (qq42 : NSA.Obj.El qq40.obj → NSA.Obj.El World) (qq43 : Plot qq42) => have qq44 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq40 :); have qq45 := (Plot.app
                            (Plot.app (@legal_shortRead G κ C qq40) qq44) (ly qq40) :); have qq46 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset Col)) (himage q S) qq40 :); have qq47 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl Time) i qq40 :); have qq48 := (Plot.app (@legal_ieval_const qq40.obj qq18.obj qq41 qq40) (plot_id qq40) :); have qq49 := (Plot.app (@legal_ieval_const qq18.obj qq1.obj qq19 qq40) qq48 :);
                            have qq50 := (Plot.app (Plot.app (Plot.app qq45 qq46) qq47) (Plot.app (Plot.asLegal qq3 qq40) qq49) :); have qq51 := (Plot.app qq50 (Plot.app (Plot.asLegal qq21 qq40) qq48) :); have qq54 := (fun
                            (qq52 : NSA.Obj.El qq40.obj) => @HEquiv.eval._proof_1 World World (act (ren q)) (qq42 qq52) :); have qq56 := (@legal_auto _ _ _ qq55 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                            ρ.1.2 ≃ ρ.2) (HEquiv World World) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                            (GermKit.U.standard Type) Transfer.Prog.empty World) World) (act (ren q))) qq40 :); have qq57 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) qq56 qq43 :); (@Plot.app _ _ _ _ _ _ _ _ qq51 (fun i => HEquiv.eval
                            (act (ren q)) (qq42 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq54 qq57) :) :); have qq60 := (@plot_fun qq18 (fun i => NSA.Obj.El World) (fun i x => Obj.Flag V) qq4 (Flag.space C) (fun i =>
                            instLawElInternalSpaceDyn World) (fun i x => Flag.instLawSpace) (fun i_1 z => shortRead Y (himage q S) i (qq2 (ieval qq19 i_1)) (qq20 i_1) (HEquiv.eval (act (ren q)) z)) qq59 :); (Plot.app (Plot.app qq34
                            (Plot.app qq39 qq21)) qq60 :) :); have qq64 := (@plot_fun qq1 (fun i => NSA.Obj.El Flip) (fun i x => Scale.R G) qq4 (Space.witness qq4) (fun i => instLawElInternalSpaceDyn Flip) (fun i x =>
                            Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 b => d2 (shortRead Y S i (qq2 i_1) b) fun z => shortRead Y (himage q S) i (qq2 i_1) b (HEquiv.eval (act (ren q)) z)) qq62 :); (Plot.app qq17 qq64 :)
                          have qq66 := @packet_nonempty (HFin rounds)
                          have qq67 := @legal_fun (NSA.Obj.El Stream) (fun x => Scale.R G) qq4 (Space.witness qq4) (instLawElInternalSpaceDyn Stream) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun b => d2
                            (shortRead Y S i i_1 b) fun z => shortRead Y (himage q S) i i_1 b (HEquiv.eval (act (ren q)) z)) qq65
                          have qq68 := @instHFiniteProdObj _ _ (instHFiniteHFin (short + 1)) (instHFiniteHFin (short + 1))
                          have qq69 := @instHFiniteArr _ _ (instHFiniteHFin rounds) qq68
                          have qq70 := @instNonemptyElProdObj _ _ instNonemptyElSize instNonemptyElSize
                          have qq71 := @instNonemptyElArr (HFin rounds) _ qq70
                          have qq72 := @instAirProdObj _ _ (@instAirOfSmallRoot _ instSmallRootSize) (@instAirOfSmallRoot _ instSmallRootSize)
                          have qq73 := @instAirArrOfSmallRoot _ _ instSmallRootTime qq72
                          have qq74 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif Stream)) (@instTestableOfAir _ qq73)
                          have qq75 := @instModMassMeasure Stream G (HDist.unif Stream)
                          have qq76 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Stream) ravg (instSummatorRElReval (HDist.measure (HDist.unif Stream))) (fun i_1 => ravg fun b => d2 (shortRead Y S i i_1 b) fun z => shortRead Y
                            (himage q S) i i_1 b (HEquiv.eval (act (ren q)) z)) qq67
                          have qq77 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                          have qq78 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ qq74) (3 * dust r) rfl
                          have qq79 := @instSupportSupp Stream (HDist.measure (HDist.unif Stream))
                          have qq80 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq74 qq75 _ qq79
                          have qq81 := @Scale.instIsStrictOrderedRingR G
                          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ qq76 qq78 True.intro qqq0)); intro w; 
                                          (suffices qqq0 : ∀ (i_1 : NSA.Obj.El Flip), (d2 (shortRead Y S i w i_1) fun z => shortRead Y (himage q S) i w i_1 (HEquiv.eval (act (ren q)) z)) ≤ 3 * dust r from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              have qq8 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                                              have qq9 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                                              have qq10 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ qq9)
                                              have qq11 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ qq8 qq10)
                                              have qq15 := @instNonemptyElProdObj _ _ (@tape_nonempty Col Row) (@tape_nonempty Col Row)
                                              have qq38 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
                                              have qq45 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El Flip) (qq3 : Plot qq2) => have qq4 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq1 :); have qq5 := (@legal_auto _ _ _
                                                (NSA.instAllLegalEl (GermKit.U.standard Type)) World qq1 :); have qq6 := (Plot.app (Plot.app (@legal_d2 G κ C qq1) qq4) qq5 :); have qq12 := (fun (qq7 : NSA.Obj.El qq1.obj) =>
                                                @testable_prod _ _ qq11 qq11 :); have qq13 := (@Plot.app _ _ _ _ _ _ _ _ qq6 qq12 (plot_proof qq12) :); have qq16 := (plot_proof (fun (qq14 : NSA.Obj.El qq1.obj) => qq15) :);
                                                have qq17 := (@Plot.app _ _ _ _ _ _ _ _ qq13 (fun (qq14 : NSA.Obj.El qq1.obj) => qq15) qq16 :); have qq18 := (Plot.app (Plot.app (@legal_shortRead G κ C qq1) qq4) (ly qq1) :);
                                                have qq19 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) S qq1 :); have qq20 := (@legal_auto _ _ _ (NSA.instAllLegalEl Time) i qq1 :); have qq21 := (@legal_auto _ _ _
                                                (NSA.instAllLegalEl Stream) w qq1 :); have qq22 := (Plot.app (Plot.app (Plot.app qq18 qq19) qq20) qq21 :); have qq42 := (fun (qq23 : Probe) (qq24 : NSA.Obj.El (Arr qq23.obj qq1.obj))
                                                (qq25 : NSA.Obj.El qq23.obj → NSA.Obj.El World) (qq26 : Plot qq25) => have qq27 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq23 :); have qq28 := (Plot.app (Plot.app
                                                (@legal_shortRead G κ C qq23) qq27) (ly qq23) :); have qq29 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset Col)) (himage q S) qq23 :); have qq30 := (@legal_auto _ _ _
                                                (NSA.instAllLegalEl Time) i qq23 :); have qq31 := (@legal_auto _ _ _ (NSA.instAllLegalEl Stream) w qq23 :); have qq32 := (Plot.app (Plot.app (Plot.app qq28 qq29) qq30) qq31 :);
                                                have qq33 := (Plot.app (@legal_ieval_const qq23.obj qq1.obj qq24 qq23) (plot_id qq23) :); have qq34 := (Plot.app qq32 (Plot.app (Plot.asLegal qq3 qq23) qq33) :); have qq37 := (fun
                                                (qq35 : NSA.Obj.El qq23.obj) => @HEquiv.eval._proof_1 World World (act (ren q)) (qq25 qq35) :); have qq39 := (@legal_auto _ _ _ qq38 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv World World) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                (GermKit.U.standard Type) Transfer.Prog.empty World) World) (act (ren q))) qq23 :); have qq40 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) qq39 qq26 :); (@Plot.app _ _ _ _ _ _ _ _ qq34
                                                (fun i => HEquiv.eval (act (ren q)) (qq25 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq37 qq40) :) :); have qq43 := (@plot_fun qq1 (fun i => NSA.Obj.El World) (fun i x => Obj.Flag V)
                                                (internalSpace Dyn) (Flag.space C) (fun i => instLawElInternalSpaceDyn World) (fun i x => Flag.instLawSpace) (fun i_1 z => shortRead Y (himage q S) i w (qq2 i_1) (HEquiv.eval (act
                                                (ren q)) z)) qq42 :); (Plot.app (Plot.app qq17 (Plot.app qq22 qq3)) qq43 :)
                                              have qq46 := @testable_prod _ _ qq11 qq11
                                              have qq47 := @legal_fun (NSA.Obj.El Flip) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Flip) (fun x =>
                                                Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => d2 (shortRead Y S i w i_1) fun z => shortRead Y (himage q S) i w i_1 (HEquiv.eval (act (ren q)) z)) qq45
                                              have qq48 := @instHFiniteArr _ _ (instHFiniteHFin rounds) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                              have qq49 := @packet_nonempty (HFin rounds)
                                              have qq50 := @instAirArrOfSmallRoot _ _ instSmallRootTime (@instAirOfSmallRoot _ qq9)
                                              have qq51 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif Flip)) (@instTestableOfAir _ qq50)
                                              have qq52 := @instModMassMeasure Flip G (HDist.unif Flip)
                                              have qq53 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Flip) ravg (instSummatorRElReval (HDist.measure (HDist.unif Flip))) (fun i_1 => d2 (shortRead Y S i w i_1) fun z => shortRead Y
                                                (himage q S) i w i_1 (HEquiv.eval (act (ren q)) z)) qq47
                                              have qq54 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                              have qq55 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ qq51) (3 * dust r) rfl
                                              have qq56 := @instSupportSupp Flip (HDist.measure (HDist.unif Flip))
                                              have qq57 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq51 qq52 _ qq56
                                              have qq58 := @Scale.instIsStrictOrderedRingR G
                                              exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ qq53 qq55 True.intro qqq0)); intro b
  have a := h.renamed (by (suffices qqq0 : ∀ (capture : ℕ) (i : Fin capture), i.val ≤ capture from (by
                              set_option backward.isDefEq.respectTransparency false in
                              have qq20 := fun (qq1 : ShelfModel.Stage) => have qq18 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 rounds qq2) => have qq16 := (fun (qq4 : Reidx qq1) (qq5 : (i : ShelfModel.Sample) → Fin (qq2
                                (qq4.run i))) (qq6 : Rep qq4.stage i qq5) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rounds _ (fun i => qq2 (qq4.run i)) (@Transfer.Prog.models_empty qq4.stage)
                                (Rep.reidx qq3 qq4) :); have qq8 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin rounds) _ i _ qq5 qq7 qq6 :); have qq9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 rounds i) _ qq8 :);
                                have qq10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (qq5 i).val) (@Transfer.Prog.models_empty qq4.stage) qq9 :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                (fixed ℕ) _ rounds _ (fun i => qq2 (qq4.run i)) qq10 (Rep.reidx qq3 qq4) :); have qq12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq11 :); have qq14 := (fun (qq13 : ShelfModel.Sample) => qqq0
                                (qq2 (qq4.run qq13)) (qq5 qq13) :); (Transfer.doneBase qq4.stage _ (Transfer.finish _ _ qq12 qq14) :) :); (Transfer.discharge _ _ Time _ _ (@Transfer.Prog.rep_readType qq1 _ _ _ _
                                (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ _ _ qq2 (@Transfer.Prog.models_empty qq1) qq3)) qq16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq18 :)
                              exact Transfer.doneClose _ _ qq20); clear i; intro capture i); omega : hval i ≤ rounds) w
    (S ∪ road (hval i+1) w b) q (fun j k => m j (fun d => deck_clear d _ k))
  rw [himage_union,himage_fix (q := q) (S := road (hval i+1) w b)
    (fun j k => m j (clear_road (by (suffices qqq0 : ∀ (capture : ℕ) (i : Fin capture), i.val + 1 ≤ capture from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have qq23 := fun (qq1 : ShelfModel.Stage) => have qq21 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 rounds qq2) => have qq19 := (fun (qq4 : Reidx qq1) (qq5 : (i : ShelfModel.Sample) → Fin (qq2
                                          (qq4.run i))) (qq6 : Rep qq4.stage i qq5) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rounds _ (fun i => qq2 (qq4.run i)) (@Transfer.Prog.models_empty qq4.stage)
                                          (Rep.reidx qq3 qq4) :); have qq8 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin rounds) _ i _ qq5 qq7 qq6 :); have qq9 := (Transfer.Prog.rep_read _ _ _ _ _
                                          (@hval._proof_1 rounds i) _ qq8 :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (qq5 i).val) (@Transfer.Prog.models_empty qq4.stage) qq9 :);
                                          have qq11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) qq10 (@Transfer.tr_std qq4.stage ℕ 1) :); have qq12 := (Transfer.Prog.rep_read _ _ _ _ _
                                          (@instAddHy._proof_1 ℕ instAddNat (hval i) 1) _ qq11 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i + 1) _ (fun i => (qq5 i).val + 1)
                                          (@Transfer.Prog.models_empty qq4.stage) qq12 :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rounds _ (fun i => qq2 (qq4.run i)) qq13 (Rep.reidx qq3 qq4) :);
                                          have qq15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq14 :); have qq17 := (fun (qq16 : ShelfModel.Sample) => qqq0 (qq2 (qq4.run qq16)) (qq5 qq16) :); (Transfer.doneBase qq4.stage _
                                          (Transfer.finish _ _ qq15 qq17) :) :); (Transfer.discharge _ _ Time _ _ (@Transfer.Prog.rep_readType qq1 _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ _ _ qq2
                                          (@Transfer.Prog.models_empty qq1) qq3)) qq19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq21 :)
                                        exact Transfer.doneClose _ _ qq23); clear i a k; intro capture i); omega) k).1)] at a
  exact a

omit h p in
theorem as_shape {a b c d : Mask}
    (ad : a ⊆ deck) (bd : b ⊆ deck) (dd : d ⊆ deck)
    (r : Rect a b c d) :
    ∃ S T A B, a = S ∪ A ∧ b = T ∪ A ∧ c = T ∪ B ∧ d = S ∪ B ∧ Shape S T A B := by
  refine ⟨a \ (a \ d), b \ (a \ d), a \ d,d \ a,
    HFinset.ext ?_,HFinset.ext ?_,HFinset.ext ?_,HFinset.ext ?_,
    fun _ h => ad (HFinset.mem_sdiff.mp h).1,
    fun _ h => bd (HFinset.mem_sdiff.mp h).1,
    fun _ h => ad (HFinset.mem_sdiff.mp h).1,
    fun _ h => dd (HFinset.mem_sdiff.mp h).1,?_,?_,?_⟩
  all_goals intro i; specialize r i; simp; tauto

set_option maxHeartbeats 4000000 in
theorem print_rect {S T A B} (e : Shape S T A B) :
    gap (Z (S∪A)) (Z (T∪A)) (Z (T∪B)) (Z (S∪B)) / W.dim ≤ mist r := by
  have ly : Legal Y := h.legal
  let a := S∪A
  let b := T∪A
  let c := T∪B
  let d := S∪B
  let g := readPair Y
  have v : g a b + g b c + g c d + g d a - g a c - g b d ≤ r / G.res Current.base ^ 38 := by
    refine le_trans ?_ (h.collect_avg e)
    unfold g readPair
    (suffices q0 : ∀ (i : NSA.Obj.El Time), ((((((ravg fun w => ravg fun b_1 => d2 (shortRead Y a i w b_1) (shortRead Y b i w b_1)) + ravg fun w => ravg fun b_1 => d2 (shortRead Y b i w b_1) (shortRead Y c i w b_1)) + ravg fun w => ravg
       fun b => d2 (shortRead Y c i w b) (shortRead Y d i w b)) + ravg fun w => ravg fun b => d2 (shortRead Y d i w b) (shortRead Y a i w b)) - ravg fun w => ravg fun b => d2 (shortRead Y a i w b) (shortRead Y c i w b)) - ravg fun w => ravg
       fun b_1 => d2 (shortRead Y b i w b_1) (shortRead Y d i w b_1)) ≤ ravg fun w => ravg fun b => bill Y i w (road (hval i + 1) w b) S T A B from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 : (Space.{1}) := internalSpace Dyn
        have q7 := @instAirProdObj _ _ (@instAirOfSmallRoot _ instSmallRootSize) (@instAirOfSmallRoot _ instSmallRootSize)
        have q8 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ instSmallRootTime q7)
        have q11 := @instHFiniteProdObj _ _ (instHFiniteHFin (short + 1)) (instHFiniteHFin (short + 1))
        have q15 := @instNonemptyElProdObj _ _ instNonemptyElSize instNonemptyElSize
        have q24 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
        have q25 := @instAirArrOfSmallRoot _ _ instSmallRootTime (@instAirOfSmallRoot _ q24)
        have q29 := @instHFiniteArr _ _ (instHFiniteHFin rounds) (@instHFiniteFixedOfFinite _ Bool.instFinite)
        have q43 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
        have q44 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q24)
        have q45 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q43 q44)
        have q49 := @instNonemptyElProdObj _ _ (@tape_nonempty Col Row) (@tape_nonempty Col Row)
        let q63 := Space.witness q4
        have q64 := @testable_prod _ _ q45 q45
        have q67 := @packet_nonempty (HFin rounds)
        have q69 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Time) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Stream q1 :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
          (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => q8) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => q8)) :); have q12 := (fun (q10 : NSA.Obj.El q1.obj) => @instHFiniteArr _ _ (instHFiniteHFin rounds) q11 :);
          have q13 := (@Plot.app _ _ _ _ _ _ _ _ q9 q12 (plot_proof q12) :); have q16 := (fun (q14 : NSA.Obj.El q1.obj) => @instNonemptyElArr (HFin rounds) _ q15 :); have q17 := (@Plot.app _ _ _ _ _ _ _ _ q13 q16 (plot_proof q16) :);
          have q66 := (fun (q18 : Probe) (q19 : NSA.Obj.El (Arr q18.obj q1.obj)) (q20 : NSA.Obj.El q18.obj → NSA.Obj.El Stream) (q21 : Plot q20) => have q22 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip q18 :);
          have q26 := (fun (q23 : NSA.Obj.El q18.obj) => @instTestableOfAir _ q25 :); have q27 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q18) q22) q26 (plot_proof q26) :); have q30 := (plot_proof (fun
          (q28 : NSA.Obj.El q18.obj) => q29) :); have q31 := (@Plot.app _ _ _ _ _ _ _ _ q27 (fun (q28 : NSA.Obj.El q18.obj) => q29) q30 :); have q33 := (fun (q32 : NSA.Obj.El q18.obj) => @packet_nonempty (HFin rounds) :);
          have q34 := (@Plot.app _ _ _ _ _ _ _ _ q31 q33 (plot_proof q33) :); have q62 := (fun (q35 : Probe) (q36 : NSA.Obj.El (Arr q35.obj q18.obj)) (q37 : NSA.Obj.El q35.obj → NSA.Obj.El Flip) (q38 : Plot q37) =>
          have q39 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q35 :); have q40 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) World q35 :); have q41 := (Plot.app (Plot.app (@legal_d2 G κ C q35) q39) q40 :);
          have q46 := (fun (q42 : NSA.Obj.El q35.obj) => @testable_prod _ _ q45 q45 :); have q47 := (@Plot.app _ _ _ _ _ _ _ _ q41 q46 (plot_proof q46) :); have q50 := (plot_proof (fun (q48 : NSA.Obj.El q35.obj) => q49) :);
          have q51 := (@Plot.app _ _ _ _ _ _ _ _ q47 (fun (q48 : NSA.Obj.El q35.obj) => q49) q50 :); have q52 := (Plot.app (Plot.app (@legal_shortRead G κ C q35) q39) (ly q35) :); have q53 := (@legal_auto _ _ _
          (NSA.instAllLegalEl Mask) a q35 :); have q54 := (Plot.app (@legal_ieval_const q35.obj q18.obj q36 q35) (plot_id q35) :); have q55 := (Plot.app (@legal_ieval_const q18.obj q1.obj q19 q35) q54 :); have q56 := (Plot.app
          (Plot.app q52 q53) (Plot.app (Plot.asLegal q3 q35) q55) :); have q57 := (Plot.app q56 (Plot.app (Plot.asLegal q21 q35) q54) :); have q58 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) b q35 :); have q59 := (Plot.app
          (Plot.app q52 q58) (Plot.app (Plot.asLegal q3 q35) q55) :); have q60 := (Plot.app q59 (Plot.app (Plot.asLegal q21 q35) q54) :); (Plot.app (Plot.app q51 (Plot.app q57 q38)) (Plot.app q60 q38) :) :); have q65 := (@plot_fun q18
          (fun i => NSA.Obj.El Flip) (fun i x => Scale.R G) q4 q63 (fun i => instLawElInternalSpaceDyn Flip) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b_1 => d2 (shortRead Y a (q2 (ieval q19 i)) (q20 i) b_1) (shortRead Y b
          (q2 (ieval q19 i)) (q20 i) b_1)) q62 :); (Plot.app q34 q65 :) :); have q68 := (@plot_fun q1 (fun i => NSA.Obj.El Stream) (fun i x => Scale.R G) q4 q63 (fun i => instLawElInternalSpaceDyn Stream) (fun i x =>
          Scale.instLawRWitnessInternalSpaceDyn G) (fun i w => ravg fun b_1 => d2 (shortRead Y a (q2 i) w b_1) (shortRead Y b (q2 i) w b_1)) q66 :); (Plot.app q17 q68 :)
        have q70 := @instHFiniteArr _ _ (instHFiniteHFin rounds) q11
        have q71 := @instNonemptyElArr (HFin rounds) _ q15
        have q72 := @legal_fun (NSA.Obj.El Time) (fun x => Scale.R G) q4 q63 (instLawElInternalSpaceDyn Time) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun w => ravg fun b_1 => d2 (shortRead Y a i w b_1)
          (shortRead Y b i w b_1)) q69
        have q73 := instHFiniteHFin rounds
        let q74 := HDist.measure (HDist.unif Time)
        have q75 := @instTestableOfAir _ (@instAirOfSmallRoot _ instSmallRootTime)
        have q76 := @HMeasure.slim_of_testable _ q74 q75
        have q77 := @instModMassMeasure Time G (HDist.unif Time)
        have q78 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Time) ravg (instSummatorRElReval q74) (fun i => ravg fun w => ravg fun b_1 => d2 (shortRead Y a i w b_1) (shortRead Y b i w b_1)) q72
        have q133 := fun (q79 : Probe) (q80 : NSA.Obj.El q79.obj → NSA.Obj.El Time) (q81 : Plot q80) => have q82 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Stream q79 :); have q84 := (plot_proof (fun
          (q83 : NSA.Obj.El q79.obj) => q8) :); have q85 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q79) q82) (fun (q83 : NSA.Obj.El q79.obj) => q8) q84 :); have q87 := (plot_proof (fun (q86 : NSA.Obj.El q79.obj) => q70) :);
          have q88 := (@Plot.app _ _ _ _ _ _ _ _ q85 (fun (q86 : NSA.Obj.El q79.obj) => q70) q87 :); have q90 := (plot_proof (fun (q89 : NSA.Obj.El q79.obj) => q71) :); have q91 := (@Plot.app _ _ _ _ _ _ _ _ q88 (fun
          (q89 : NSA.Obj.El q79.obj) => q71) q90 :); have q131 := (fun (q92 : Probe) (q93 : NSA.Obj.El (Arr q92.obj q79.obj)) (q94 : NSA.Obj.El q92.obj → NSA.Obj.El Stream) (q95 : Plot q94) => have q96 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip q92 :); have q98 := (fun (q97 : NSA.Obj.El q92.obj) => @instTestableOfAir _ q25 :); have q99 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q92) q96) q98
          (plot_proof q98) :); have q101 := (plot_proof (fun (q100 : NSA.Obj.El q92.obj) => q29) :); have q102 := (@Plot.app _ _ _ _ _ _ _ _ q99 (fun (q100 : NSA.Obj.El q92.obj) => q29) q101 :); have q104 := (plot_proof (fun
          (q103 : NSA.Obj.El q92.obj) => q67) :); have q105 := (@Plot.app _ _ _ _ _ _ _ _ q102 (fun (q103 : NSA.Obj.El q92.obj) => q67) q104 :); have q129 := (fun (q106 : Probe) (q107 : NSA.Obj.El (Arr q106.obj q92.obj))
          (q108 : NSA.Obj.El q106.obj → NSA.Obj.El Flip) (q109 : Plot q108) => have q110 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q106 :); have q111 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) World q106 :); have q112 := (Plot.app (Plot.app (@legal_d2 G κ C q106) q110) q111 :); have q114 := (plot_proof (fun (q113 : NSA.Obj.El q106.obj) => q64) :); have q115 := (@Plot.app _ _ _ _ _ _ _ _ q112
          (fun (q113 : NSA.Obj.El q106.obj) => q64) q114 :); have q117 := (plot_proof (fun (q116 : NSA.Obj.El q106.obj) => q49) :); have q118 := (@Plot.app _ _ _ _ _ _ _ _ q115 (fun (q116 : NSA.Obj.El q106.obj) => q49) q117 :);
          have q119 := (Plot.app (Plot.app (@legal_shortRead G κ C q106) q110) (ly q106) :); have q120 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) b q106 :); have q121 := (Plot.app (@legal_ieval_const q106.obj q92.obj q107 q106)
          (plot_id q106) :); have q122 := (Plot.app (@legal_ieval_const q92.obj q79.obj q93 q106) q121 :); have q123 := (Plot.app (Plot.app q119 q120) (Plot.app (Plot.asLegal q81 q106) q122) :); have q124 := (Plot.app q123 (Plot.app
          (Plot.asLegal q95 q106) q121) :); have q125 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) c q106 :); have q126 := (Plot.app (Plot.app q119 q125) (Plot.app (Plot.asLegal q81 q106) q122) :); have q127 := (Plot.app q126 (Plot.app
          (Plot.asLegal q95 q106) q121) :); (Plot.app (Plot.app q118 (Plot.app q124 q109)) (Plot.app q127 q109) :) :); have q130 := (@plot_fun q92 (fun i => NSA.Obj.El Flip) (fun i x => Scale.R G) q4 q63 (fun i =>
          instLawElInternalSpaceDyn Flip) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b_1 => d2 (shortRead Y b (q80 (ieval q93 i)) (q94 i) b_1) (shortRead Y c (q80 (ieval q93 i)) (q94 i) b_1)) q129 :);
          (Plot.app q105 q130 :) :); have q132 := (@plot_fun q79 (fun i => NSA.Obj.El Stream) (fun i x => Scale.R G) q4 q63 (fun i => instLawElInternalSpaceDyn Stream) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i w => ravg
          fun b_1 => d2 (shortRead Y b (q80 i) w b_1) (shortRead Y c (q80 i) w b_1)) q131 :); (Plot.app q91 q132 :)
        have q134 := @legal_fun (NSA.Obj.El Time) (fun x => Scale.R G) q4 q63 (instLawElInternalSpaceDyn Time) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun w => ravg fun b_1 => d2 (shortRead Y b i w b_1)
          (shortRead Y c i w b_1)) q133
        have q135 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Time) ravg (instSummatorRElReval q74) (fun i => ravg fun w => ravg fun b_1 => d2 (shortRead Y b i w b_1) (shortRead Y c i w b_1)) q134
        have q190 := fun (q136 : Probe) (q137 : NSA.Obj.El q136.obj → NSA.Obj.El Time) (q138 : Plot q137) => have q139 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Stream q136 :); have q141 := (plot_proof (fun
          (q140 : NSA.Obj.El q136.obj) => q8) :); have q142 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q136) q139) (fun (q140 : NSA.Obj.El q136.obj) => q8) q141 :); have q144 := (plot_proof (fun
          (q143 : NSA.Obj.El q136.obj) => q70) :); have q145 := (@Plot.app _ _ _ _ _ _ _ _ q142 (fun (q143 : NSA.Obj.El q136.obj) => q70) q144 :); have q147 := (plot_proof (fun (q146 : NSA.Obj.El q136.obj) => q71) :);
          have q148 := (@Plot.app _ _ _ _ _ _ _ _ q145 (fun (q146 : NSA.Obj.El q136.obj) => q71) q147 :); have q188 := (fun (q149 : Probe) (q150 : NSA.Obj.El (Arr q149.obj q136.obj)) (q151 : NSA.Obj.El q149.obj → NSA.Obj.El Stream)
          (q152 : Plot q151) => have q153 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip q149 :); have q155 := (fun (q154 : NSA.Obj.El q149.obj) => @instTestableOfAir _ q25 :);
          have q156 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q149) q153) q155 (plot_proof q155) :); have q158 := (plot_proof (fun (q157 : NSA.Obj.El q149.obj) => q29) :); have q159 := (@Plot.app _ _ _ _ _ _ _ _ q156 (fun
          (q157 : NSA.Obj.El q149.obj) => q29) q158 :); have q161 := (plot_proof (fun (q160 : NSA.Obj.El q149.obj) => q67) :); have q162 := (@Plot.app _ _ _ _ _ _ _ _ q159 (fun (q160 : NSA.Obj.El q149.obj) => q67) q161 :); have q186 := (fun
          (q163 : Probe) (q164 : NSA.Obj.El (Arr q163.obj q149.obj)) (q165 : NSA.Obj.El q163.obj → NSA.Obj.El Flip) (q166 : Plot q165) => have q167 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q163 :); have q168 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (GermKit.U.standard Type)) World q163 :); have q169 := (Plot.app (Plot.app (@legal_d2 G κ C q163) q167) q168 :); have q171 := (plot_proof (fun (q170 : NSA.Obj.El q163.obj) => q64) :);
          have q172 := (@Plot.app _ _ _ _ _ _ _ _ q169 (fun (q170 : NSA.Obj.El q163.obj) => q64) q171 :); have q174 := (plot_proof (fun (q173 : NSA.Obj.El q163.obj) => q49) :); have q175 := (@Plot.app _ _ _ _ _ _ _ _ q172 (fun
          (q173 : NSA.Obj.El q163.obj) => q49) q174 :); have q176 := (Plot.app (Plot.app (@legal_shortRead G κ C q163) q167) (ly q163) :); have q177 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) c q163 :); have q178 := (Plot.app
          (@legal_ieval_const q163.obj q149.obj q164 q163) (plot_id q163) :); have q179 := (Plot.app (@legal_ieval_const q149.obj q136.obj q150 q163) q178 :); have q180 := (Plot.app (Plot.app q176 q177) (Plot.app
          (Plot.asLegal q138 q163) q179) :); have q181 := (Plot.app q180 (Plot.app (Plot.asLegal q152 q163) q178) :); have q182 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) d q163 :); have q183 := (Plot.app (Plot.app q176 q182) (Plot.app
          (Plot.asLegal q138 q163) q179) :); have q184 := (Plot.app q183 (Plot.app (Plot.asLegal q152 q163) q178) :); (Plot.app (Plot.app q175 (Plot.app q181 q166)) (Plot.app q184 q166) :) :); have q187 := (@plot_fun q149 (fun i =>
          NSA.Obj.El Flip) (fun i x => Scale.R G) q4 q63 (fun i => instLawElInternalSpaceDyn Flip) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => d2 (shortRead Y c (q137 (ieval q150 i)) (q151 i) b) (shortRead Y d (q137
          (ieval q150 i)) (q151 i) b)) q186 :); (Plot.app q162 q187 :) :); have q189 := (@plot_fun q136 (fun i => NSA.Obj.El Stream) (fun i x => Scale.R G) q4 q63 (fun i => instLawElInternalSpaceDyn Stream) (fun i x =>
          Scale.instLawRWitnessInternalSpaceDyn G) (fun i w => ravg fun b => d2 (shortRead Y c (q137 i) w b) (shortRead Y d (q137 i) w b)) q188 :); (Plot.app q148 q189 :)
        have q191 := @legal_fun (NSA.Obj.El Time) (fun x => Scale.R G) q4 q63 (instLawElInternalSpaceDyn Time) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun w => ravg fun b => d2 (shortRead Y c i w b)
          (shortRead Y d i w b)) q190
        have q192 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Time) ravg (instSummatorRElReval q74) (fun i => ravg fun w => ravg fun b => d2 (shortRead Y c i w b) (shortRead Y d i w b)) q191
        have q247 := fun (q193 : Probe) (q194 : NSA.Obj.El q193.obj → NSA.Obj.El Time) (q195 : Plot q194) => have q196 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Stream q193 :); have q198 := (plot_proof (fun
          (q197 : NSA.Obj.El q193.obj) => q8) :); have q199 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q193) q196) (fun (q197 : NSA.Obj.El q193.obj) => q8) q198 :); have q201 := (plot_proof (fun
          (q200 : NSA.Obj.El q193.obj) => q70) :); have q202 := (@Plot.app _ _ _ _ _ _ _ _ q199 (fun (q200 : NSA.Obj.El q193.obj) => q70) q201 :); have q204 := (plot_proof (fun (q203 : NSA.Obj.El q193.obj) => q71) :);
          have q205 := (@Plot.app _ _ _ _ _ _ _ _ q202 (fun (q203 : NSA.Obj.El q193.obj) => q71) q204 :); have q245 := (fun (q206 : Probe) (q207 : NSA.Obj.El (Arr q206.obj q193.obj)) (q208 : NSA.Obj.El q206.obj → NSA.Obj.El Stream)
          (q209 : Plot q208) => have q210 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip q206 :); have q212 := (fun (q211 : NSA.Obj.El q206.obj) => @instTestableOfAir _ q25 :);
          have q213 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q206) q210) q212 (plot_proof q212) :); have q215 := (plot_proof (fun (q214 : NSA.Obj.El q206.obj) => q29) :); have q216 := (@Plot.app _ _ _ _ _ _ _ _ q213 (fun
          (q214 : NSA.Obj.El q206.obj) => q29) q215 :); have q218 := (plot_proof (fun (q217 : NSA.Obj.El q206.obj) => q67) :); have q219 := (@Plot.app _ _ _ _ _ _ _ _ q216 (fun (q217 : NSA.Obj.El q206.obj) => q67) q218 :); have q243 := (fun
          (q220 : Probe) (q221 : NSA.Obj.El (Arr q220.obj q206.obj)) (q222 : NSA.Obj.El q220.obj → NSA.Obj.El Flip) (q223 : Plot q222) => have q224 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q220 :); have q225 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (GermKit.U.standard Type)) World q220 :); have q226 := (Plot.app (Plot.app (@legal_d2 G κ C q220) q224) q225 :); have q228 := (plot_proof (fun (q227 : NSA.Obj.El q220.obj) => q64) :);
          have q229 := (@Plot.app _ _ _ _ _ _ _ _ q226 (fun (q227 : NSA.Obj.El q220.obj) => q64) q228 :); have q231 := (plot_proof (fun (q230 : NSA.Obj.El q220.obj) => q49) :); have q232 := (@Plot.app _ _ _ _ _ _ _ _ q229 (fun
          (q230 : NSA.Obj.El q220.obj) => q49) q231 :); have q233 := (Plot.app (Plot.app (@legal_shortRead G κ C q220) q224) (ly q220) :); have q234 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) d q220 :); have q235 := (Plot.app
          (@legal_ieval_const q220.obj q206.obj q221 q220) (plot_id q220) :); have q236 := (Plot.app (@legal_ieval_const q206.obj q193.obj q207 q220) q235 :); have q237 := (Plot.app (Plot.app q233 q234) (Plot.app
          (Plot.asLegal q195 q220) q236) :); have q238 := (Plot.app q237 (Plot.app (Plot.asLegal q209 q220) q235) :); have q239 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) a q220 :); have q240 := (Plot.app (Plot.app q233 q239) (Plot.app
          (Plot.asLegal q195 q220) q236) :); have q241 := (Plot.app q240 (Plot.app (Plot.asLegal q209 q220) q235) :); (Plot.app (Plot.app q232 (Plot.app q238 q223)) (Plot.app q241 q223) :) :); have q244 := (@plot_fun q206 (fun i =>
          NSA.Obj.El Flip) (fun i x => Scale.R G) q4 q63 (fun i => instLawElInternalSpaceDyn Flip) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => d2 (shortRead Y d (q194 (ieval q207 i)) (q208 i) b) (shortRead Y a (q194
          (ieval q207 i)) (q208 i) b)) q243 :); (Plot.app q219 q244 :) :); have q246 := (@plot_fun q193 (fun i => NSA.Obj.El Stream) (fun i x => Scale.R G) q4 q63 (fun i => instLawElInternalSpaceDyn Stream) (fun i x =>
          Scale.instLawRWitnessInternalSpaceDyn G) (fun i w => ravg fun b => d2 (shortRead Y d (q194 i) w b) (shortRead Y a (q194 i) w b)) q245 :); (Plot.app q205 q246 :)
        have q248 := @legal_fun (NSA.Obj.El Time) (fun x => Scale.R G) q4 q63 (instLawElInternalSpaceDyn Time) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun w => ravg fun b => d2 (shortRead Y d i w b)
          (shortRead Y a i w b)) q247
        have q249 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Time) ravg (instSummatorRElReval q74) (fun i => ravg fun w => ravg fun b => d2 (shortRead Y d i w b) (shortRead Y a i w b)) q248
        have q250 := Sums.add _ (Sums.add _ (Sums.add _ q78 q135) q192) q249
        have q305 := fun (q251 : Probe) (q252 : NSA.Obj.El q251.obj → NSA.Obj.El Time) (q253 : Plot q252) => have q254 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Stream q251 :); have q256 := (plot_proof (fun
          (q255 : NSA.Obj.El q251.obj) => q8) :); have q257 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q251) q254) (fun (q255 : NSA.Obj.El q251.obj) => q8) q256 :); have q259 := (plot_proof (fun
          (q258 : NSA.Obj.El q251.obj) => q70) :); have q260 := (@Plot.app _ _ _ _ _ _ _ _ q257 (fun (q258 : NSA.Obj.El q251.obj) => q70) q259 :); have q262 := (plot_proof (fun (q261 : NSA.Obj.El q251.obj) => q71) :);
          have q263 := (@Plot.app _ _ _ _ _ _ _ _ q260 (fun (q261 : NSA.Obj.El q251.obj) => q71) q262 :); have q303 := (fun (q264 : Probe) (q265 : NSA.Obj.El (Arr q264.obj q251.obj)) (q266 : NSA.Obj.El q264.obj → NSA.Obj.El Stream)
          (q267 : Plot q266) => have q268 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip q264 :); have q270 := (fun (q269 : NSA.Obj.El q264.obj) => @instTestableOfAir _ q25 :);
          have q271 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q264) q268) q270 (plot_proof q270) :); have q273 := (plot_proof (fun (q272 : NSA.Obj.El q264.obj) => q29) :); have q274 := (@Plot.app _ _ _ _ _ _ _ _ q271 (fun
          (q272 : NSA.Obj.El q264.obj) => q29) q273 :); have q276 := (plot_proof (fun (q275 : NSA.Obj.El q264.obj) => q67) :); have q277 := (@Plot.app _ _ _ _ _ _ _ _ q274 (fun (q275 : NSA.Obj.El q264.obj) => q67) q276 :); have q301 := (fun
          (q278 : Probe) (q279 : NSA.Obj.El (Arr q278.obj q264.obj)) (q280 : NSA.Obj.El q278.obj → NSA.Obj.El Flip) (q281 : Plot q280) => have q282 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q278 :); have q283 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (GermKit.U.standard Type)) World q278 :); have q284 := (Plot.app (Plot.app (@legal_d2 G κ C q278) q282) q283 :); have q286 := (plot_proof (fun (q285 : NSA.Obj.El q278.obj) => q64) :);
          have q287 := (@Plot.app _ _ _ _ _ _ _ _ q284 (fun (q285 : NSA.Obj.El q278.obj) => q64) q286 :); have q289 := (plot_proof (fun (q288 : NSA.Obj.El q278.obj) => q49) :); have q290 := (@Plot.app _ _ _ _ _ _ _ _ q287 (fun
          (q288 : NSA.Obj.El q278.obj) => q49) q289 :); have q291 := (Plot.app (Plot.app (@legal_shortRead G κ C q278) q282) (ly q278) :); have q292 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) a q278 :); have q293 := (Plot.app
          (@legal_ieval_const q278.obj q264.obj q279 q278) (plot_id q278) :); have q294 := (Plot.app (@legal_ieval_const q264.obj q251.obj q265 q278) q293 :); have q295 := (Plot.app (Plot.app q291 q292) (Plot.app
          (Plot.asLegal q253 q278) q294) :); have q296 := (Plot.app q295 (Plot.app (Plot.asLegal q267 q278) q293) :); have q297 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) c q278 :); have q298 := (Plot.app (Plot.app q291 q297) (Plot.app
          (Plot.asLegal q253 q278) q294) :); have q299 := (Plot.app q298 (Plot.app (Plot.asLegal q267 q278) q293) :); (Plot.app (Plot.app q290 (Plot.app q296 q281)) (Plot.app q299 q281) :) :); have q302 := (@plot_fun q264 (fun i =>
          NSA.Obj.El Flip) (fun i x => Scale.R G) q4 q63 (fun i => instLawElInternalSpaceDyn Flip) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => d2 (shortRead Y a (q252 (ieval q265 i)) (q266 i) b) (shortRead Y c (q252
          (ieval q265 i)) (q266 i) b)) q301 :); (Plot.app q277 q302 :) :); have q304 := (@plot_fun q251 (fun i => NSA.Obj.El Stream) (fun i x => Scale.R G) q4 q63 (fun i => instLawElInternalSpaceDyn Stream) (fun i x =>
          Scale.instLawRWitnessInternalSpaceDyn G) (fun i w => ravg fun b => d2 (shortRead Y a (q252 i) w b) (shortRead Y c (q252 i) w b)) q303 :); (Plot.app q263 q304 :)
        have q306 := @legal_fun (NSA.Obj.El Time) (fun x => Scale.R G) q4 q63 (instLawElInternalSpaceDyn Time) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun w => ravg fun b => d2 (shortRead Y a i w b)
          (shortRead Y c i w b)) q305
        have q307 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Time) ravg (instSummatorRElReval q74) (fun i => ravg fun w => ravg fun b => d2 (shortRead Y a i w b) (shortRead Y c i w b)) q306
        have q362 := fun (q308 : Probe) (q309 : NSA.Obj.El q308.obj → NSA.Obj.El Time) (q310 : Plot q309) => have q311 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Stream q308 :); have q313 := (plot_proof (fun
          (q312 : NSA.Obj.El q308.obj) => q8) :); have q314 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q308) q311) (fun (q312 : NSA.Obj.El q308.obj) => q8) q313 :); have q316 := (plot_proof (fun
          (q315 : NSA.Obj.El q308.obj) => q70) :); have q317 := (@Plot.app _ _ _ _ _ _ _ _ q314 (fun (q315 : NSA.Obj.El q308.obj) => q70) q316 :); have q319 := (plot_proof (fun (q318 : NSA.Obj.El q308.obj) => q71) :);
          have q320 := (@Plot.app _ _ _ _ _ _ _ _ q317 (fun (q318 : NSA.Obj.El q308.obj) => q71) q319 :); have q360 := (fun (q321 : Probe) (q322 : NSA.Obj.El (Arr q321.obj q308.obj)) (q323 : NSA.Obj.El q321.obj → NSA.Obj.El Stream)
          (q324 : Plot q323) => have q325 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip q321 :); have q327 := (fun (q326 : NSA.Obj.El q321.obj) => @instTestableOfAir _ q25 :);
          have q328 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q321) q325) q327 (plot_proof q327) :); have q330 := (plot_proof (fun (q329 : NSA.Obj.El q321.obj) => q29) :); have q331 := (@Plot.app _ _ _ _ _ _ _ _ q328 (fun
          (q329 : NSA.Obj.El q321.obj) => q29) q330 :); have q333 := (plot_proof (fun (q332 : NSA.Obj.El q321.obj) => q67) :); have q334 := (@Plot.app _ _ _ _ _ _ _ _ q331 (fun (q332 : NSA.Obj.El q321.obj) => q67) q333 :); have q358 := (fun
          (q335 : Probe) (q336 : NSA.Obj.El (Arr q335.obj q321.obj)) (q337 : NSA.Obj.El q335.obj → NSA.Obj.El Flip) (q338 : Plot q337) => have q339 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q335 :); have q340 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (GermKit.U.standard Type)) World q335 :); have q341 := (Plot.app (Plot.app (@legal_d2 G κ C q335) q339) q340 :); have q343 := (plot_proof (fun (q342 : NSA.Obj.El q335.obj) => q64) :);
          have q344 := (@Plot.app _ _ _ _ _ _ _ _ q341 (fun (q342 : NSA.Obj.El q335.obj) => q64) q343 :); have q346 := (plot_proof (fun (q345 : NSA.Obj.El q335.obj) => q49) :); have q347 := (@Plot.app _ _ _ _ _ _ _ _ q344 (fun
          (q345 : NSA.Obj.El q335.obj) => q49) q346 :); have q348 := (Plot.app (Plot.app (@legal_shortRead G κ C q335) q339) (ly q335) :); have q349 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) b q335 :); have q350 := (Plot.app
          (@legal_ieval_const q335.obj q321.obj q336 q335) (plot_id q335) :); have q351 := (Plot.app (@legal_ieval_const q321.obj q308.obj q322 q335) q350 :); have q352 := (Plot.app (Plot.app q348 q349) (Plot.app
          (Plot.asLegal q310 q335) q351) :); have q353 := (Plot.app q352 (Plot.app (Plot.asLegal q324 q335) q350) :); have q354 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) d q335 :); have q355 := (Plot.app (Plot.app q348 q354) (Plot.app
          (Plot.asLegal q310 q335) q351) :); have q356 := (Plot.app q355 (Plot.app (Plot.asLegal q324 q335) q350) :); (Plot.app (Plot.app q347 (Plot.app q353 q338)) (Plot.app q356 q338) :) :); have q359 := (@plot_fun q321 (fun i =>
          NSA.Obj.El Flip) (fun i x => Scale.R G) q4 q63 (fun i => instLawElInternalSpaceDyn Flip) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b_1 => d2 (shortRead Y b (q309 (ieval q322 i)) (q323 i) b_1) (shortRead Y d (q309
          (ieval q322 i)) (q323 i) b_1)) q358 :); (Plot.app q334 q359 :) :); have q361 := (@plot_fun q308 (fun i => NSA.Obj.El Stream) (fun i x => Scale.R G) q4 q63 (fun i => instLawElInternalSpaceDyn Stream) (fun i x =>
          Scale.instLawRWitnessInternalSpaceDyn G) (fun i w => ravg fun b_1 => d2 (shortRead Y b (q309 i) w b_1) (shortRead Y d (q309 i) w b_1)) q360 :); (Plot.app q320 q361 :)
        have q363 := @legal_fun (NSA.Obj.El Time) (fun x => Scale.R G) q4 q63 (instLawElInternalSpaceDyn Time) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun w => ravg fun b_1 => d2 (shortRead Y b i w b_1)
          (shortRead Y d i w b_1)) q362
        have q364 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Time) ravg (instSummatorRElReval q74) (fun i => ravg fun w => ravg fun b_1 => d2 (shortRead Y b i w b_1) (shortRead Y d i w b_1)) q363
        have q409 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
        have q426 := fun (q365 : Probe) (q366 : NSA.Obj.El q365.obj → NSA.Obj.El Time) (q367 : Plot q366) => have q368 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Stream q365 :); have q370 := (plot_proof (fun
          (q369 : NSA.Obj.El q365.obj) => q8) :); have q371 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q365) q368) (fun (q369 : NSA.Obj.El q365.obj) => q8) q370 :); have q373 := (plot_proof (fun
          (q372 : NSA.Obj.El q365.obj) => q70) :); have q374 := (@Plot.app _ _ _ _ _ _ _ _ q371 (fun (q372 : NSA.Obj.El q365.obj) => q70) q373 :); have q376 := (plot_proof (fun (q375 : NSA.Obj.El q365.obj) => q71) :);
          have q377 := (@Plot.app _ _ _ _ _ _ _ _ q374 (fun (q375 : NSA.Obj.El q365.obj) => q71) q376 :); have q424 := (fun (q378 : Probe) (q379 : NSA.Obj.El (Arr q378.obj q365.obj)) (q380 : NSA.Obj.El q378.obj → NSA.Obj.El Stream)
          (q381 : Plot q380) => have q382 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip q378 :); have q384 := (fun (q383 : NSA.Obj.El q378.obj) => @instTestableOfAir _ q25 :);
          have q385 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q378) q382) q384 (plot_proof q384) :); have q387 := (plot_proof (fun (q386 : NSA.Obj.El q378.obj) => q29) :); have q388 := (@Plot.app _ _ _ _ _ _ _ _ q385 (fun
          (q386 : NSA.Obj.El q378.obj) => q29) q387 :); have q390 := (plot_proof (fun (q389 : NSA.Obj.El q378.obj) => q67) :); have q391 := (@Plot.app _ _ _ _ _ _ _ _ q388 (fun (q389 : NSA.Obj.El q378.obj) => q67) q390 :); have q422 := (fun
          (q392 : Probe) (q393 : NSA.Obj.El (Arr q392.obj q378.obj)) (q394 : NSA.Obj.El q392.obj → NSA.Obj.El Flip) (q395 : Plot q394) => have q396 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q392 :); have q397 := (Plot.app (Plot.app
          (@legal_bill G κ C q392) q396) (ly q392) :); have q398 := (Plot.app (@legal_ieval_const q392.obj q378.obj q393 q392) (plot_id q392) :); have q399 := (Plot.app (@legal_ieval_const q378.obj q365.obj q379 q392) q398 :);
          have q400 := (Plot.app q397 (Plot.app (Plot.asLegal q367 q392) q399) :); have q401 := (Plot.app q400 (Plot.app (Plot.asLegal q381 q392) q398) :); have q404 := (fun (q402 : NSA.Obj.El q392.obj) => @instAddHy._proof_1 ℕ instAddNat
          (hval (q366 (ieval q379 (ieval q393 q402)))) 1 :); have q405 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q392 :); have q408 := (fun (q406 : NSA.Obj.El q392.obj) => @hval._proof_1 rounds
          (q366 (ieval q379 (ieval q393 q406))) :); have q410 := (@legal_auto _ _ _ q409 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty rounds) q392 :); have q411 := (Transfer.Prog.plot_push _ (fun ρ =>
          Fin ρ.2) q410 (Plot.app (Plot.asLegal q367 q392) q399) :); have q412 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q366 (ieval q379 (ieval q393 i)))) q405 (@Transfer.Prog.plot_read _ _ _ _ _ _ q408 q411) :);
          have q413 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q392 :); have q414 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q404 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q412 q413) :); have q415 := (Plot.app (Plot.app
          (legal_road q392) q414) (Plot.app (Plot.asLegal q381 q392) q398) :); have q416 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) S q392 :); have q417 := (Plot.app (Plot.app q401 (Plot.app q415 q395)) q416 :);
          have q418 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) T q392 :); have q419 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) A q392 :); have q420 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) B q392 :); (Plot.app (Plot.app
          (Plot.app q417 q418) q419) q420 :) :); have q423 := (@plot_fun q378 (fun i => NSA.Obj.El Flip) (fun i x => Scale.R G) q4 q63 (fun i => instLawElInternalSpaceDyn Flip) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
          (fun i b => bill Y (q366 (ieval q379 i)) (q380 i) (road (hval (q366 (ieval q379 i)) + 1) (q380 i) b) S T A B) q422 :); (Plot.app q391 q423 :) :); have q425 := (@plot_fun q365 (fun i => NSA.Obj.El Stream) (fun i x =>
          Scale.R G) q4 q63 (fun i => instLawElInternalSpaceDyn Stream) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i w => ravg fun b => bill Y (q366 i) w (road (hval (q366 i) + 1) w b) S T A B) q424 :); (Plot.app q377 q425 :)
        have q427 := @legal_fun (NSA.Obj.El Time) (fun x => Scale.R G) q4 q63 (instLawElInternalSpaceDyn Time) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun w => ravg fun b => bill Y i w (road
          (hval i + 1) w b) S T A B) q426
        have q428 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Time) ravg (instSummatorRElReval q74) (fun i => ravg fun w => ravg fun b => bill Y i w (road (hval i + 1) w b) S T A B) q427
        have q429 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q76 q77 _ (@instSupportSupp Time q74)
        have q430 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (Sums.sub _ (Sums.sub _ q250 q307) q364) q428 True.intro q0)); intro i; 
                        (suffices q0 : ∀ (x25 : NSA.Obj.El Stream), @LE.le (Scale.R G) _ (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (@HAdd.hAdd (Scale.R G) (Scale.R G) (Scale.R G) _
                           (@HAdd.hAdd (Scale.R G) (Scale.R G) (Scale.R G) _ (@HAdd.hAdd (Scale.R G) (Scale.R G) (Scale.R G) _ (@ravg G Flip readPair._proof_3 readPair._proof_4 (fun (x26 : NSA.Obj.El Flip) =>
                           @d2 G κ C V World readPair._proof_5 readPair._proof_6 (shortRead Y a i x25 x26) (shortRead Y b i x25 x26))) (@ravg G Flip readPair._proof_3 readPair._proof_4 (fun (x26 : NSA.Obj.El Flip) =>
                           @d2 G κ C V World readPair._proof_5 readPair._proof_6 (shortRead Y b i x25 x26) (shortRead Y c i x25 x26)))) (@ravg G Flip readPair._proof_3 readPair._proof_4 (fun (x26 : NSA.Obj.El Flip) =>
                           @d2 G κ C V World readPair._proof_5 readPair._proof_6 (shortRead Y c i x25 x26) (shortRead Y d i x25 x26)))) (@ravg G Flip readPair._proof_3 readPair._proof_4 (fun (x26 : NSA.Obj.El Flip) =>
                           @d2 G κ C V World readPair._proof_5 readPair._proof_6 (shortRead Y d i x25 x26) (shortRead Y a i x25 x26)))) (@ravg G Flip readPair._proof_3 readPair._proof_4 (fun (x26 : NSA.Obj.El Flip) =>
                           @d2 G κ C V World readPair._proof_5 readPair._proof_6 (shortRead Y a i x25 x26) (shortRead Y c i x25 x26)))) (@ravg G Flip readPair._proof_3 readPair._proof_4 (fun (x26 : NSA.Obj.El Flip) =>
                           @d2 G κ C V World readPair._proof_5 readPair._proof_6 (shortRead Y b i x25 x26) (shortRead Y d i x25 x26)))) (ravg fun b => bill Y i x25 (road (hval i + 1) x25 b) S T A B) from (by
                            set_option backward.isDefEq.respectTransparency false in
                            let q4 : (Space.{1}) := internalSpace Dyn
                            have q7 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                            have q8 := @instAirArrOfSmallRoot _ _ instSmallRootTime (@instAirOfSmallRoot _ q7)
                            have q12 := @instHFiniteArr _ _ (instHFiniteHFin rounds) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                            have q26 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                            have q27 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q7)
                            have q28 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q26 q27)
                            have q32 := @instNonemptyElProdObj _ _ (@tape_nonempty Col Row) (@tape_nonempty Col Row)
                            let q44 := Space.witness q4
                            have q45 := @testable_prod _ _ q28 q28
                            have q47 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Stream) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip q1 :); have q9 := (fun
                              (q6 : NSA.Obj.El q1.obj) => @instTestableOfAir _ q8 :); have q10 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q1) q5) q9 (plot_proof q9) :); have q13 := (plot_proof (fun
                              (q11 : NSA.Obj.El q1.obj) => q12) :); have q14 := (@Plot.app _ _ _ _ _ _ _ _ q10 (fun (q11 : NSA.Obj.El q1.obj) => q12) q13 :); have q16 := (fun (q15 : NSA.Obj.El q1.obj) => @packet_nonempty (HFin rounds) :);
                              have q17 := (@Plot.app _ _ _ _ _ _ _ _ q14 q16 (plot_proof q16) :); have q43 := (fun (q18 : Probe) (q19 : NSA.Obj.El (Arr q18.obj q1.obj)) (q20 : NSA.Obj.El q18.obj → NSA.Obj.El Flip) (q21 : Plot q20) =>
                              have q22 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q18 :); have q23 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) World q18 :); have q24 := (Plot.app (Plot.app
                              (@legal_d2 G κ C q18) q22) q23 :); have q29 := (fun (q25 : NSA.Obj.El q18.obj) => @testable_prod _ _ q28 q28 :); have q30 := (@Plot.app _ _ _ _ _ _ _ _ q24 q29 (plot_proof q29) :); have q33 := (plot_proof (fun
                              (q31 : NSA.Obj.El q18.obj) => q32) :); have q34 := (@Plot.app _ _ _ _ _ _ _ _ q30 (fun (q31 : NSA.Obj.El q18.obj) => q32) q33 :); have q35 := (Plot.app (Plot.app (@legal_shortRead G κ C q18) q22) (ly q18) :);
                              have q36 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) a q18 :); have q37 := (@legal_auto _ _ _ (NSA.instAllLegalEl Time) i q18 :); have q38 := (Plot.app (@legal_ieval_const q18.obj q1.obj q19 q18)
                              (plot_id q18) :); have q39 := (Plot.app (Plot.app (Plot.app q35 q36) q37) (Plot.app (Plot.asLegal q3 q18) q38) :); have q40 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) b q18 :); have q41 := (Plot.app
                              (Plot.app (Plot.app q35 q40) q37) (Plot.app (Plot.asLegal q3 q18) q38) :); (Plot.app (Plot.app q34 (Plot.app q39 q21)) (Plot.app q41 q21) :) :); have q46 := (@plot_fun q1 (fun i => NSA.Obj.El Flip) (fun i x =>
                              Scale.R G) q4 q44 (fun i => instLawElInternalSpaceDyn Flip) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 b_1 => d2 (shortRead Y a i (q2 i_1) b_1) (shortRead Y b i (q2 i_1) b_1)) q43 :);
                              (Plot.app q17 q46 :)
                            have q48 := @packet_nonempty (HFin rounds)
                            have q49 := @legal_fun (NSA.Obj.El Stream) (fun x => Scale.R G) q4 q44 (instLawElInternalSpaceDyn Stream) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun b_1 => d2
                              (shortRead Y a i i_1 b_1) (shortRead Y b i i_1 b_1)) q47
                            have q50 := @instHFiniteProdObj _ _ (instHFiniteHFin (short + 1)) (instHFiniteHFin (short + 1))
                            have q51 := @instHFiniteArr _ _ (instHFiniteHFin rounds) q50
                            have q52 := @instNonemptyElProdObj _ _ instNonemptyElSize instNonemptyElSize
                            have q53 := @instNonemptyElArr (HFin rounds) _ q52
                            let q54 := HDist.measure (HDist.unif Stream)
                            have q55 := @instAirProdObj _ _ (@instAirOfSmallRoot _ instSmallRootSize) (@instAirOfSmallRoot _ instSmallRootSize)
                            have q56 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ instSmallRootTime q55)
                            have q57 := @HMeasure.slim_of_testable _ q54 q56
                            have q58 := @instModMassMeasure Stream G (HDist.unif Stream)
                            have q59 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Stream) ravg (instSummatorRElReval q54) (fun i_1 => ravg fun b_1 => d2 (shortRead Y a i i_1 b_1) (shortRead Y b i i_1 b_1)) q49
                            have q96 := fun (q60 : Probe) (q61 : NSA.Obj.El q60.obj → NSA.Obj.El Stream) (q62 : Plot q61) => have q63 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip q60 :); have q65 := (fun
                              (q64 : NSA.Obj.El q60.obj) => @instTestableOfAir _ q8 :); have q66 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q60) q63) q65 (plot_proof q65) :); have q68 := (plot_proof (fun
                              (q67 : NSA.Obj.El q60.obj) => q12) :); have q69 := (@Plot.app _ _ _ _ _ _ _ _ q66 (fun (q67 : NSA.Obj.El q60.obj) => q12) q68 :); have q71 := (plot_proof (fun (q70 : NSA.Obj.El q60.obj) => q48) :);
                              have q72 := (@Plot.app _ _ _ _ _ _ _ _ q69 (fun (q70 : NSA.Obj.El q60.obj) => q48) q71 :); have q94 := (fun (q73 : Probe) (q74 : NSA.Obj.El (Arr q73.obj q60.obj)) (q75 : NSA.Obj.El q73.obj → NSA.Obj.El Flip)
                              (q76 : Plot q75) => have q77 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q73 :); have q78 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) World q73 :); have q79 := (Plot.app (Plot.app
                              (@legal_d2 G κ C q73) q77) q78 :); have q81 := (plot_proof (fun (q80 : NSA.Obj.El q73.obj) => q45) :); have q82 := (@Plot.app _ _ _ _ _ _ _ _ q79 (fun (q80 : NSA.Obj.El q73.obj) => q45) q81 :);
                              have q84 := (plot_proof (fun (q83 : NSA.Obj.El q73.obj) => q32) :); have q85 := (@Plot.app _ _ _ _ _ _ _ _ q82 (fun (q83 : NSA.Obj.El q73.obj) => q32) q84 :); have q86 := (Plot.app (Plot.app
                              (@legal_shortRead G κ C q73) q77) (ly q73) :); have q87 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) b q73 :); have q88 := (@legal_auto _ _ _ (NSA.instAllLegalEl Time) i q73 :); have q89 := (Plot.app
                              (@legal_ieval_const q73.obj q60.obj q74 q73) (plot_id q73) :); have q90 := (Plot.app (Plot.app (Plot.app q86 q87) q88) (Plot.app (Plot.asLegal q62 q73) q89) :); have q91 := (@legal_auto _ _ _
                              (NSA.instAllLegalEl Mask) c q73 :); have q92 := (Plot.app (Plot.app (Plot.app q86 q91) q88) (Plot.app (Plot.asLegal q62 q73) q89) :); (Plot.app (Plot.app q85 (Plot.app q90 q76)) (Plot.app q92 q76) :) :);
                              have q95 := (@plot_fun q60 (fun i => NSA.Obj.El Flip) (fun i x => Scale.R G) q4 q44 (fun i => instLawElInternalSpaceDyn Flip) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 b_1 => d2
                              (shortRead Y b i (q61 i_1) b_1) (shortRead Y c i (q61 i_1) b_1)) q94 :); (Plot.app q72 q95 :)
                            have q97 := @legal_fun (NSA.Obj.El Stream) (fun x => Scale.R G) q4 q44 (instLawElInternalSpaceDyn Stream) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun b_1 => d2
                              (shortRead Y b i i_1 b_1) (shortRead Y c i i_1 b_1)) q96
                            have q98 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Stream) ravg (instSummatorRElReval q54) (fun i_1 => ravg fun b_1 => d2 (shortRead Y b i i_1 b_1) (shortRead Y c i i_1 b_1)) q97
                            have q135 := fun (q99 : Probe) (q100 : NSA.Obj.El q99.obj → NSA.Obj.El Stream) (q101 : Plot q100) => have q102 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip q99 :); have q104 := (fun
                              (q103 : NSA.Obj.El q99.obj) => @instTestableOfAir _ q8 :); have q105 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q99) q102) q104 (plot_proof q104) :); have q107 := (plot_proof (fun
                              (q106 : NSA.Obj.El q99.obj) => q12) :); have q108 := (@Plot.app _ _ _ _ _ _ _ _ q105 (fun (q106 : NSA.Obj.El q99.obj) => q12) q107 :); have q110 := (plot_proof (fun (q109 : NSA.Obj.El q99.obj) => q48) :);
                              have q111 := (@Plot.app _ _ _ _ _ _ _ _ q108 (fun (q109 : NSA.Obj.El q99.obj) => q48) q110 :); have q133 := (fun (q112 : Probe) (q113 : NSA.Obj.El (Arr q112.obj q99.obj))
                              (q114 : NSA.Obj.El q112.obj → NSA.Obj.El Flip) (q115 : Plot q114) => have q116 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q112 :); have q117 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                              (GermKit.U.standard Type)) World q112 :); have q118 := (Plot.app (Plot.app (@legal_d2 G κ C q112) q116) q117 :); have q120 := (plot_proof (fun (q119 : NSA.Obj.El q112.obj) => q45) :);
                              have q121 := (@Plot.app _ _ _ _ _ _ _ _ q118 (fun (q119 : NSA.Obj.El q112.obj) => q45) q120 :); have q123 := (plot_proof (fun (q122 : NSA.Obj.El q112.obj) => q32) :);
                              have q124 := (@Plot.app _ _ _ _ _ _ _ _ q121 (fun (q122 : NSA.Obj.El q112.obj) => q32) q123 :); have q125 := (Plot.app (Plot.app (@legal_shortRead G κ C q112) q116) (ly q112) :); have q126 := (@legal_auto _ _ _
                              (NSA.instAllLegalEl Mask) c q112 :); have q127 := (@legal_auto _ _ _ (NSA.instAllLegalEl Time) i q112 :); have q128 := (Plot.app (@legal_ieval_const q112.obj q99.obj q113 q112) (plot_id q112) :);
                              have q129 := (Plot.app (Plot.app (Plot.app q125 q126) q127) (Plot.app (Plot.asLegal q101 q112) q128) :); have q130 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) d q112 :); have q131 := (Plot.app (Plot.app
                              (Plot.app q125 q130) q127) (Plot.app (Plot.asLegal q101 q112) q128) :); (Plot.app (Plot.app q124 (Plot.app q129 q115)) (Plot.app q131 q115) :) :); have q134 := (@plot_fun q99 (fun i => NSA.Obj.El Flip)
                              (fun i x => Scale.R G) q4 q44 (fun i => instLawElInternalSpaceDyn Flip) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 b => d2 (shortRead Y c i (q100 i_1) b) (shortRead Y d i
                              (q100 i_1) b)) q133 :); (Plot.app q111 q134 :)
                            have q136 := @legal_fun (NSA.Obj.El Stream) (fun x => Scale.R G) q4 q44 (instLawElInternalSpaceDyn Stream) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun b => d2 (shortRead Y c i i_1 b)
                              (shortRead Y d i i_1 b)) q135
                            have q137 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Stream) ravg (instSummatorRElReval q54) (fun i_1 => ravg fun b => d2 (shortRead Y c i i_1 b) (shortRead Y d i i_1 b)) q136
                            have q174 := fun (q138 : Probe) (q139 : NSA.Obj.El q138.obj → NSA.Obj.El Stream) (q140 : Plot q139) => have q141 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip q138 :);
                              have q143 := (fun (q142 : NSA.Obj.El q138.obj) => @instTestableOfAir _ q8 :); have q144 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q138) q141) q143 (plot_proof q143) :); have q146 := (plot_proof
                              (fun (q145 : NSA.Obj.El q138.obj) => q12) :); have q147 := (@Plot.app _ _ _ _ _ _ _ _ q144 (fun (q145 : NSA.Obj.El q138.obj) => q12) q146 :); have q149 := (plot_proof (fun (q148 : NSA.Obj.El q138.obj) =>
                              q48) :); have q150 := (@Plot.app _ _ _ _ _ _ _ _ q147 (fun (q148 : NSA.Obj.El q138.obj) => q48) q149 :); have q172 := (fun (q151 : Probe) (q152 : NSA.Obj.El (Arr q151.obj q138.obj))
                              (q153 : NSA.Obj.El q151.obj → NSA.Obj.El Flip) (q154 : Plot q153) => have q155 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q151 :); have q156 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                              (GermKit.U.standard Type)) World q151 :); have q157 := (Plot.app (Plot.app (@legal_d2 G κ C q151) q155) q156 :); have q159 := (plot_proof (fun (q158 : NSA.Obj.El q151.obj) => q45) :);
                              have q160 := (@Plot.app _ _ _ _ _ _ _ _ q157 (fun (q158 : NSA.Obj.El q151.obj) => q45) q159 :); have q162 := (plot_proof (fun (q161 : NSA.Obj.El q151.obj) => q32) :);
                              have q163 := (@Plot.app _ _ _ _ _ _ _ _ q160 (fun (q161 : NSA.Obj.El q151.obj) => q32) q162 :); have q164 := (Plot.app (Plot.app (@legal_shortRead G κ C q151) q155) (ly q151) :); have q165 := (@legal_auto _ _ _
                              (NSA.instAllLegalEl Mask) d q151 :); have q166 := (@legal_auto _ _ _ (NSA.instAllLegalEl Time) i q151 :); have q167 := (Plot.app (@legal_ieval_const q151.obj q138.obj q152 q151) (plot_id q151) :);
                              have q168 := (Plot.app (Plot.app (Plot.app q164 q165) q166) (Plot.app (Plot.asLegal q140 q151) q167) :); have q169 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) a q151 :); have q170 := (Plot.app (Plot.app
                              (Plot.app q164 q169) q166) (Plot.app (Plot.asLegal q140 q151) q167) :); (Plot.app (Plot.app q163 (Plot.app q168 q154)) (Plot.app q170 q154) :) :); have q173 := (@plot_fun q138 (fun i => NSA.Obj.El Flip)
                              (fun i x => Scale.R G) q4 q44 (fun i => instLawElInternalSpaceDyn Flip) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 b => d2 (shortRead Y d i (q139 i_1) b) (shortRead Y a i
                              (q139 i_1) b)) q172 :); (Plot.app q150 q173 :)
                            have q175 := @legal_fun (NSA.Obj.El Stream) (fun x => Scale.R G) q4 q44 (instLawElInternalSpaceDyn Stream) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun b => d2 (shortRead Y d i i_1 b)
                              (shortRead Y a i i_1 b)) q174
                            have q176 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Stream) ravg (instSummatorRElReval q54) (fun i_1 => ravg fun b => d2 (shortRead Y d i i_1 b) (shortRead Y a i i_1 b)) q175
                            have q177 := Sums.add _ (Sums.add _ (Sums.add _ q59 q98) q137) q176
                            have q214 := fun (q178 : Probe) (q179 : NSA.Obj.El q178.obj → NSA.Obj.El Stream) (q180 : Plot q179) => have q181 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip q178 :);
                              have q183 := (fun (q182 : NSA.Obj.El q178.obj) => @instTestableOfAir _ q8 :); have q184 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q178) q181) q183 (plot_proof q183) :); have q186 := (plot_proof
                              (fun (q185 : NSA.Obj.El q178.obj) => q12) :); have q187 := (@Plot.app _ _ _ _ _ _ _ _ q184 (fun (q185 : NSA.Obj.El q178.obj) => q12) q186 :); have q189 := (plot_proof (fun (q188 : NSA.Obj.El q178.obj) =>
                              q48) :); have q190 := (@Plot.app _ _ _ _ _ _ _ _ q187 (fun (q188 : NSA.Obj.El q178.obj) => q48) q189 :); have q212 := (fun (q191 : Probe) (q192 : NSA.Obj.El (Arr q191.obj q178.obj))
                              (q193 : NSA.Obj.El q191.obj → NSA.Obj.El Flip) (q194 : Plot q193) => have q195 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q191 :); have q196 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                              (GermKit.U.standard Type)) World q191 :); have q197 := (Plot.app (Plot.app (@legal_d2 G κ C q191) q195) q196 :); have q199 := (plot_proof (fun (q198 : NSA.Obj.El q191.obj) => q45) :);
                              have q200 := (@Plot.app _ _ _ _ _ _ _ _ q197 (fun (q198 : NSA.Obj.El q191.obj) => q45) q199 :); have q202 := (plot_proof (fun (q201 : NSA.Obj.El q191.obj) => q32) :);
                              have q203 := (@Plot.app _ _ _ _ _ _ _ _ q200 (fun (q201 : NSA.Obj.El q191.obj) => q32) q202 :); have q204 := (Plot.app (Plot.app (@legal_shortRead G κ C q191) q195) (ly q191) :); have q205 := (@legal_auto _ _ _
                              (NSA.instAllLegalEl Mask) a q191 :); have q206 := (@legal_auto _ _ _ (NSA.instAllLegalEl Time) i q191 :); have q207 := (Plot.app (@legal_ieval_const q191.obj q178.obj q192 q191) (plot_id q191) :);
                              have q208 := (Plot.app (Plot.app (Plot.app q204 q205) q206) (Plot.app (Plot.asLegal q180 q191) q207) :); have q209 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) c q191 :); have q210 := (Plot.app (Plot.app
                              (Plot.app q204 q209) q206) (Plot.app (Plot.asLegal q180 q191) q207) :); (Plot.app (Plot.app q203 (Plot.app q208 q194)) (Plot.app q210 q194) :) :); have q213 := (@plot_fun q178 (fun i => NSA.Obj.El Flip)
                              (fun i x => Scale.R G) q4 q44 (fun i => instLawElInternalSpaceDyn Flip) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 b => d2 (shortRead Y a i (q179 i_1) b) (shortRead Y c i
                              (q179 i_1) b)) q212 :); (Plot.app q190 q213 :)
                            have q215 := @legal_fun (NSA.Obj.El Stream) (fun x => Scale.R G) q4 q44 (instLawElInternalSpaceDyn Stream) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun b => d2 (shortRead Y a i i_1 b)
                              (shortRead Y c i i_1 b)) q214
                            have q216 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Stream) ravg (instSummatorRElReval q54) (fun i_1 => ravg fun b => d2 (shortRead Y a i i_1 b) (shortRead Y c i i_1 b)) q215
                            have q253 := fun (q217 : Probe) (q218 : NSA.Obj.El q217.obj → NSA.Obj.El Stream) (q219 : Plot q218) => have q220 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip q217 :);
                              have q222 := (fun (q221 : NSA.Obj.El q217.obj) => @instTestableOfAir _ q8 :); have q223 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q217) q220) q222 (plot_proof q222) :); have q225 := (plot_proof
                              (fun (q224 : NSA.Obj.El q217.obj) => q12) :); have q226 := (@Plot.app _ _ _ _ _ _ _ _ q223 (fun (q224 : NSA.Obj.El q217.obj) => q12) q225 :); have q228 := (plot_proof (fun (q227 : NSA.Obj.El q217.obj) =>
                              q48) :); have q229 := (@Plot.app _ _ _ _ _ _ _ _ q226 (fun (q227 : NSA.Obj.El q217.obj) => q48) q228 :); have q251 := (fun (q230 : Probe) (q231 : NSA.Obj.El (Arr q230.obj q217.obj))
                              (q232 : NSA.Obj.El q230.obj → NSA.Obj.El Flip) (q233 : Plot q232) => have q234 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q230 :); have q235 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                              (GermKit.U.standard Type)) World q230 :); have q236 := (Plot.app (Plot.app (@legal_d2 G κ C q230) q234) q235 :); have q238 := (plot_proof (fun (q237 : NSA.Obj.El q230.obj) => q45) :);
                              have q239 := (@Plot.app _ _ _ _ _ _ _ _ q236 (fun (q237 : NSA.Obj.El q230.obj) => q45) q238 :); have q241 := (plot_proof (fun (q240 : NSA.Obj.El q230.obj) => q32) :);
                              have q242 := (@Plot.app _ _ _ _ _ _ _ _ q239 (fun (q240 : NSA.Obj.El q230.obj) => q32) q241 :); have q243 := (Plot.app (Plot.app (@legal_shortRead G κ C q230) q234) (ly q230) :); have q244 := (@legal_auto _ _ _
                              (NSA.instAllLegalEl Mask) b q230 :); have q245 := (@legal_auto _ _ _ (NSA.instAllLegalEl Time) i q230 :); have q246 := (Plot.app (@legal_ieval_const q230.obj q217.obj q231 q230) (plot_id q230) :);
                              have q247 := (Plot.app (Plot.app (Plot.app q243 q244) q245) (Plot.app (Plot.asLegal q219 q230) q246) :); have q248 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) d q230 :); have q249 := (Plot.app (Plot.app
                              (Plot.app q243 q248) q245) (Plot.app (Plot.asLegal q219 q230) q246) :); (Plot.app (Plot.app q242 (Plot.app q247 q233)) (Plot.app q249 q233) :) :); have q252 := (@plot_fun q217 (fun i => NSA.Obj.El Flip)
                              (fun i x => Scale.R G) q4 q44 (fun i => instLawElInternalSpaceDyn Flip) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 b_1 => d2 (shortRead Y b i (q218 i_1) b_1) (shortRead Y d i
                              (q218 i_1) b_1)) q251 :); (Plot.app q229 q252 :)
                            have q254 := @legal_fun (NSA.Obj.El Stream) (fun x => Scale.R G) q4 q44 (instLawElInternalSpaceDyn Stream) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun b_1 => d2
                              (shortRead Y b i i_1 b_1) (shortRead Y d i i_1 b_1)) q253
                            have q255 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Stream) ravg (instSummatorRElReval q54) (fun i_1 => ravg fun b_1 => d2 (shortRead Y b i i_1 b_1) (shortRead Y d i i_1 b_1)) q254
                            have q288 := fun (q256 : Probe) (q257 : NSA.Obj.El q256.obj → NSA.Obj.El Stream) (q258 : Plot q257) => have q259 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip q256 :);
                              have q261 := (fun (q260 : NSA.Obj.El q256.obj) => @instTestableOfAir _ q8 :); have q262 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q256) q259) q261 (plot_proof q261) :); have q264 := (plot_proof
                              (fun (q263 : NSA.Obj.El q256.obj) => q12) :); have q265 := (@Plot.app _ _ _ _ _ _ _ _ q262 (fun (q263 : NSA.Obj.El q256.obj) => q12) q264 :); have q267 := (plot_proof (fun (q266 : NSA.Obj.El q256.obj) =>
                              q48) :); have q268 := (@Plot.app _ _ _ _ _ _ _ _ q265 (fun (q266 : NSA.Obj.El q256.obj) => q48) q267 :); have q286 := (fun (q269 : Probe) (q270 : NSA.Obj.El (Arr q269.obj q256.obj))
                              (q271 : NSA.Obj.El q269.obj → NSA.Obj.El Flip) (q272 : Plot q271) => have q273 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q269 :); have q274 := (Plot.app (Plot.app (@legal_bill G κ C q269) q273)
                              (ly q269) :); have q275 := (@legal_auto _ _ _ (NSA.instAllLegalEl Time) i q269 :); have q276 := (Plot.app (@legal_ieval_const q269.obj q256.obj q270 q269) (plot_id q269) :); have q277 := (Plot.app
                              (Plot.app q274 q275) (Plot.app (Plot.asLegal q258 q269) q276) :); have q278 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval i + 1) q269 :); have q279 := (Plot.app (Plot.app (legal_road q269) q278)
                              (Plot.app (Plot.asLegal q258 q269) q276) :); have q280 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) S q269 :); have q281 := (Plot.app (Plot.app q277 (Plot.app q279 q272)) q280 :);
                              have q282 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) T q269 :); have q283 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) A q269 :); have q284 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) B q269 :);
                              (Plot.app (Plot.app (Plot.app q281 q282) q283) q284 :) :); have q287 := (@plot_fun q256 (fun i => NSA.Obj.El Flip) (fun i x => Scale.R G) q4 q44 (fun i => instLawElInternalSpaceDyn Flip) (fun i x =>
                              Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 b => bill Y i (q257 i_1) (road (hval i + 1) (q257 i_1) b) S T A B) q286 :); (Plot.app q268 q287 :)
                            have q289 := @legal_fun (NSA.Obj.El Stream) (fun x => Scale.R G) q4 q44 (instLawElInternalSpaceDyn Stream) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun b => bill Y i i_1 (road
                              (hval i + 1) i_1 b) S T A B) q288
                            have q290 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Stream) ravg (instSummatorRElReval q54) (fun i_1 => ravg fun b => bill Y i i_1 (road (hval i + 1) i_1 b) S T A B) q289
                            have q291 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q57 q58 _ (@instSupportSupp Stream q54)
                            have q292 := @Scale.instIsStrictOrderedRingR G
                            exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (Sums.sub _ (Sums.sub _ q177 q216) q255) q290 True.intro q0)); intro w; 
                                            (suffices q0 : ∀ (x26 : NSA.Obj.El Flip), @LE.le (Scale.R G) _ (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (@HAdd.hAdd (Scale.R G)
                                               (Scale.R G) (Scale.R G) _ (@HAdd.hAdd (Scale.R G) (Scale.R G) (Scale.R G) _ (@HAdd.hAdd (Scale.R G) (Scale.R G) (Scale.R G) _ (@d2 G κ C V World readPair._proof_5 readPair._proof_6
                                               (shortRead Y a i w x26) (shortRead Y b i w x26)) (@d2 G κ C V World readPair._proof_5 readPair._proof_6 (shortRead Y b i w x26) (shortRead Y c i w x26)))
                                               (@d2 G κ C V World readPair._proof_5 readPair._proof_6 (shortRead Y c i w x26) (shortRead Y d i w x26))) (@d2 G κ C V World readPair._proof_5 readPair._proof_6 (shortRead Y d i w x26)
                                               (shortRead Y a i w x26))) (@d2 G κ C V World readPair._proof_5 readPair._proof_6 (shortRead Y a i w x26) (shortRead Y c i w x26))) (@d2 G κ C V World readPair._proof_5 readPair._proof_6
                                               (shortRead Y b i w x26) (shortRead Y d i w x26))) (bill Y i w (road (hval i + 1) w x26) S T A B) from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                let q4 : (Space.{1}) := internalSpace Dyn
                                                have q8 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                                                have q9 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                                                have q10 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q9)
                                                have q11 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q8 q10)
                                                have q15 := @instNonemptyElProdObj _ _ (@tape_nonempty Col Row) (@tape_nonempty Col Row)
                                                have q25 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Flip) (q3 : Plot q2) => have q5 := (Plot.app (@legal_d2 G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :);
                                                  have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) World q1 :); have q12 := (fun (q7 : NSA.Obj.El q1.obj) => @testable_prod _ _ q11 q11 :);
                                                  have q13 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q5 q6) q12 (plot_proof q12) :); have q16 := (plot_proof (fun (q14 : NSA.Obj.El q1.obj) => q15) :); have q17 := (@Plot.app _ _ _ _ _ _ _ _ q13
                                                  (fun (q14 : NSA.Obj.El q1.obj) => q15) q16 :); have q18 := (Plot.app (@legal_shortRead G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q19 := (Plot.app (Plot.app q18
                                                  (ly q1)) (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) a q1) :); have q20 := (Plot.app q19 (@legal_auto _ _ _ (NSA.instAllLegalEl Time) i q1) :); have q21 := (@legal_auto _ _ _
                                                  (NSA.instAllLegalEl Stream) w q1 :); have q22 := (Plot.app (Plot.app q18 (ly q1)) (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) b q1) :); have q23 := (Plot.app q22 (@legal_auto _ _ _
                                                  (NSA.instAllLegalEl Time) i q1) :); (Plot.app (Plot.app q17 (Plot.app (Plot.app q20 q21) q3)) (Plot.app (Plot.app q23 q21) q3) :)
                                                let q26 := Space.witness q4
                                                have q27 := @testable_prod _ _ q11 q11
                                                have q28 := @legal_fun (NSA.Obj.El Flip) (fun x => Scale.R G) q4 q26 (instLawElInternalSpaceDyn Flip) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => d2 (shortRead Y a i w i_1)
                                                  (shortRead Y b i w i_1)) q25
                                                have q29 := @instHFiniteArr _ _ (instHFiniteHFin rounds) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                                have q30 := @packet_nonempty (HFin rounds)
                                                let q31 := HDist.measure (HDist.unif Flip)
                                                have q32 := @instAirArrOfSmallRoot _ _ instSmallRootTime (@instAirOfSmallRoot _ q9)
                                                have q33 := @HMeasure.slim_of_testable _ q31 (@instTestableOfAir _ q32)
                                                have q34 := @instModMassMeasure Flip G (HDist.unif Flip)
                                                have q35 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Flip) ravg (instSummatorRElReval q31) (fun i_1 => d2 (shortRead Y a i w i_1) (shortRead Y b i w i_1)) q28
                                                have q55 := fun (q36 : Probe) (q37 : NSA.Obj.El q36.obj → NSA.Obj.El Flip) (q38 : Plot q37) => have q39 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q36 :); have q40 := (@legal_auto _ _ _
                                                  (NSA.instAllLegalEl (GermKit.U.standard Type)) World q36 :); have q41 := (Plot.app (Plot.app (@legal_d2 G κ C q36) q39) q40 :); have q43 := (plot_proof (fun (q42 : NSA.Obj.El q36.obj) =>
                                                  q27) :); have q44 := (@Plot.app _ _ _ _ _ _ _ _ q41 (fun (q42 : NSA.Obj.El q36.obj) => q27) q43 :); have q46 := (plot_proof (fun (q45 : NSA.Obj.El q36.obj) => q15) :);
                                                  have q47 := (@Plot.app _ _ _ _ _ _ _ _ q44 (fun (q45 : NSA.Obj.El q36.obj) => q15) q46 :); have q48 := (Plot.app (Plot.app (@legal_shortRead G κ C q36) q39) (ly q36) :);
                                                  have q49 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) b q36 :); have q50 := (@legal_auto _ _ _ (NSA.instAllLegalEl Time) i q36 :); have q51 := (@legal_auto _ _ _
                                                  (NSA.instAllLegalEl Stream) w q36 :); have q52 := (Plot.app (Plot.app (Plot.app (Plot.app q48 q49) q50) q51) q38 :); have q53 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) c q36 :);
                                                  have q54 := (Plot.app (Plot.app (Plot.app (Plot.app q48 q53) q50) q51) q38 :); (Plot.app (Plot.app q47 q52) q54 :)
                                                have q56 := @legal_fun (NSA.Obj.El Flip) (fun x => Scale.R G) q4 q26 (instLawElInternalSpaceDyn Flip) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => d2 (shortRead Y b i w i_1)
                                                  (shortRead Y c i w i_1)) q55
                                                have q57 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Flip) ravg (instSummatorRElReval q31) (fun i_1 => d2 (shortRead Y b i w i_1) (shortRead Y c i w i_1)) q56
                                                have q77 := fun (q58 : Probe) (q59 : NSA.Obj.El q58.obj → NSA.Obj.El Flip) (q60 : Plot q59) => have q61 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q58 :); have q62 := (@legal_auto _ _ _
                                                  (NSA.instAllLegalEl (GermKit.U.standard Type)) World q58 :); have q63 := (Plot.app (Plot.app (@legal_d2 G κ C q58) q61) q62 :); have q65 := (plot_proof (fun (q64 : NSA.Obj.El q58.obj) =>
                                                  q27) :); have q66 := (@Plot.app _ _ _ _ _ _ _ _ q63 (fun (q64 : NSA.Obj.El q58.obj) => q27) q65 :); have q68 := (plot_proof (fun (q67 : NSA.Obj.El q58.obj) => q15) :);
                                                  have q69 := (@Plot.app _ _ _ _ _ _ _ _ q66 (fun (q67 : NSA.Obj.El q58.obj) => q15) q68 :); have q70 := (Plot.app (Plot.app (@legal_shortRead G κ C q58) q61) (ly q58) :);
                                                  have q71 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) c q58 :); have q72 := (@legal_auto _ _ _ (NSA.instAllLegalEl Time) i q58 :); have q73 := (@legal_auto _ _ _
                                                  (NSA.instAllLegalEl Stream) w q58 :); have q74 := (Plot.app (Plot.app (Plot.app (Plot.app q70 q71) q72) q73) q60 :); have q75 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) d q58 :);
                                                  have q76 := (Plot.app (Plot.app (Plot.app (Plot.app q70 q75) q72) q73) q60 :); (Plot.app (Plot.app q69 q74) q76 :)
                                                have q78 := @legal_fun (NSA.Obj.El Flip) (fun x => Scale.R G) q4 q26 (instLawElInternalSpaceDyn Flip) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => d2 (shortRead Y c i w i_1)
                                                  (shortRead Y d i w i_1)) q77
                                                have q79 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Flip) ravg (instSummatorRElReval q31) (fun i_1 => d2 (shortRead Y c i w i_1) (shortRead Y d i w i_1)) q78
                                                have q99 := fun (q80 : Probe) (q81 : NSA.Obj.El q80.obj → NSA.Obj.El Flip) (q82 : Plot q81) => have q83 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q80 :); have q84 := (@legal_auto _ _ _
                                                  (NSA.instAllLegalEl (GermKit.U.standard Type)) World q80 :); have q85 := (Plot.app (Plot.app (@legal_d2 G κ C q80) q83) q84 :); have q87 := (plot_proof (fun (q86 : NSA.Obj.El q80.obj) =>
                                                  q27) :); have q88 := (@Plot.app _ _ _ _ _ _ _ _ q85 (fun (q86 : NSA.Obj.El q80.obj) => q27) q87 :); have q90 := (plot_proof (fun (q89 : NSA.Obj.El q80.obj) => q15) :);
                                                  have q91 := (@Plot.app _ _ _ _ _ _ _ _ q88 (fun (q89 : NSA.Obj.El q80.obj) => q15) q90 :); have q92 := (Plot.app (Plot.app (@legal_shortRead G κ C q80) q83) (ly q80) :);
                                                  have q93 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) d q80 :); have q94 := (@legal_auto _ _ _ (NSA.instAllLegalEl Time) i q80 :); have q95 := (@legal_auto _ _ _
                                                  (NSA.instAllLegalEl Stream) w q80 :); have q96 := (Plot.app (Plot.app (Plot.app (Plot.app q92 q93) q94) q95) q82 :); have q97 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) a q80 :);
                                                  have q98 := (Plot.app (Plot.app (Plot.app (Plot.app q92 q97) q94) q95) q82 :); (Plot.app (Plot.app q91 q96) q98 :)
                                                have q100 := @legal_fun (NSA.Obj.El Flip) (fun x => Scale.R G) q4 q26 (instLawElInternalSpaceDyn Flip) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => d2 (shortRead Y d i w i_1)
                                                  (shortRead Y a i w i_1)) q99
                                                have q101 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Flip) ravg (instSummatorRElReval q31) (fun i_1 => d2 (shortRead Y d i w i_1) (shortRead Y a i w i_1)) q100
                                                have q102 := Sums.add _ (Sums.add _ (Sums.add _ q35 q57) q79) q101
                                                have q123 := fun (q103 : Probe) (q104 : NSA.Obj.El q103.obj → NSA.Obj.El Flip) (q105 : Plot q104) => have q106 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q103 :);
                                                  have q107 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) World q103 :); have q108 := (Plot.app (Plot.app (@legal_d2 G κ C q103) q106) q107 :); have q110 := (plot_proof
                                                  (fun (q109 : NSA.Obj.El q103.obj) => q27) :); have q111 := (@Plot.app _ _ _ _ _ _ _ _ q108 (fun (q109 : NSA.Obj.El q103.obj) => q27) q110 :); have q113 := (plot_proof (fun
                                                  (q112 : NSA.Obj.El q103.obj) => q15) :); have q114 := (@Plot.app _ _ _ _ _ _ _ _ q111 (fun (q112 : NSA.Obj.El q103.obj) => q15) q113 :); have q115 := (Plot.app (Plot.app
                                                  (@legal_shortRead G κ C q103) q106) (ly q103) :); have q116 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) a q103 :); have q117 := (@legal_auto _ _ _ (NSA.instAllLegalEl Time) i q103 :);
                                                  have q118 := (@legal_auto _ _ _ (NSA.instAllLegalEl Stream) w q103 :); have q119 := (Plot.app (Plot.app (Plot.app q115 q116) q117) q118 :); have q120 := (@legal_auto _ _ _
                                                  (NSA.instAllLegalEl Mask) c q103 :); have q121 := (Plot.app (Plot.app (Plot.app q115 q120) q117) q118 :); (Plot.app (Plot.app q114 (Plot.app q119 q105)) (Plot.app q121 q105) :)
                                                have q124 := @legal_fun (NSA.Obj.El Flip) (fun x => Scale.R G) q4 q26 (instLawElInternalSpaceDyn Flip) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => d2 (shortRead Y a i w i_1)
                                                  (shortRead Y c i w i_1)) q123
                                                have q125 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Flip) ravg (instSummatorRElReval q31) (fun i_1 => d2 (shortRead Y a i w i_1) (shortRead Y c i w i_1)) q124
                                                have q146 := fun (q126 : Probe) (q127 : NSA.Obj.El q126.obj → NSA.Obj.El Flip) (q128 : Plot q127) => have q129 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q126 :);
                                                  have q130 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) World q126 :); have q131 := (Plot.app (Plot.app (@legal_d2 G κ C q126) q129) q130 :); have q133 := (plot_proof
                                                  (fun (q132 : NSA.Obj.El q126.obj) => q27) :); have q134 := (@Plot.app _ _ _ _ _ _ _ _ q131 (fun (q132 : NSA.Obj.El q126.obj) => q27) q133 :); have q136 := (plot_proof (fun
                                                  (q135 : NSA.Obj.El q126.obj) => q15) :); have q137 := (@Plot.app _ _ _ _ _ _ _ _ q134 (fun (q135 : NSA.Obj.El q126.obj) => q15) q136 :); have q138 := (Plot.app (Plot.app
                                                  (@legal_shortRead G κ C q126) q129) (ly q126) :); have q139 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) b q126 :); have q140 := (@legal_auto _ _ _ (NSA.instAllLegalEl Time) i q126 :);
                                                  have q141 := (@legal_auto _ _ _ (NSA.instAllLegalEl Stream) w q126 :); have q142 := (Plot.app (Plot.app (Plot.app q138 q139) q140) q141 :); have q143 := (@legal_auto _ _ _
                                                  (NSA.instAllLegalEl Mask) d q126 :); have q144 := (Plot.app (Plot.app (Plot.app q138 q143) q140) q141 :); (Plot.app (Plot.app q137 (Plot.app q142 q128)) (Plot.app q144 q128) :)
                                                have q147 := @legal_fun (NSA.Obj.El Flip) (fun x => Scale.R G) q4 q26 (instLawElInternalSpaceDyn Flip) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => d2 (shortRead Y b i w i_1)
                                                  (shortRead Y d i w i_1)) q146
                                                have q148 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Flip) ravg (instSummatorRElReval q31) (fun i_1 => d2 (shortRead Y b i w i_1) (shortRead Y d i w i_1)) q147
                                                have q164 := fun (q149 : Probe) (q150 : NSA.Obj.El q149.obj → NSA.Obj.El Flip) (q151 : Plot q150) => have q152 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q149 :); have q153 := (Plot.app
                                                  (Plot.app (@legal_bill G κ C q149) q152) (ly q149) :); have q154 := (@legal_auto _ _ _ (NSA.instAllLegalEl Time) i q149 :); have q155 := (@legal_auto _ _ _
                                                  (NSA.instAllLegalEl Stream) w q149 :); have q156 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval i + 1) q149 :); have q157 := (Plot.app (Plot.app (Plot.app
                                                  (legal_road q149) q156) q155) q151 :); have q158 := (Plot.app (Plot.app (Plot.app q153 q154) q155) q157 :); have q159 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) S q149 :);
                                                  have q160 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) T q149 :); have q161 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) A q149 :); have q162 := (Plot.app (Plot.app
                                                  (Plot.app q158 q159) q160) q161 :); have q163 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) B q149 :); (Plot.app q162 q163 :)
                                                have q165 := @legal_fun (NSA.Obj.El Flip) (fun x => Scale.R G) q4 q26 (instLawElInternalSpaceDyn Flip) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => bill Y i w (road
                                                  (hval i + 1) w i_1) S T A B) q164
                                                have q166 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Flip) ravg (instSummatorRElReval q31) (fun i_1 => bill Y i w (road (hval i + 1) w i_1) S T A B) q165
                                                have q167 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q33 q34 _ (@instSupportSupp Flip q31)
                                                have q168 := @Scale.instIsStrictOrderedRingR G
                                                exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (Sums.sub _ (Sums.sub _ q102 q125) q148) q166 True.intro q0)); intro z
    have uc (S A) : S ∪ A ∪ road (hval i+1) w z = S ∪ road (hval i+1) w z ∪ A :=
      HFinset.ext (by intro; simp; tauto)
    simp only [shortRead,a,b,c,d]
    rw [uc S A,uc S B,uc T A,uc T B]
    exact le_rfl
  have k s t := abs_le.mp (print_pair p s t)
  change gap (Z a) (Z b) (Z c) (Z d) / _ ≤ _
  unfold gap; simp only [sub_div,add_div]
  have d6 : r / G.res Current.base ^ 38 + 6*dust r ≤ mist r := by
    unfold dust mist; (set_option backward.isDefEq.respectTransparency false in
                       let q2 : (Hy ℝ) := hnatCast Current.base
                       let q3 := Scale.res G q2
                       let q4 := r / q3 ^ 38
                       have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
                       let q6 : (Hy ℝ) := hnatCast cols
                       let q7 := Scale.res G q6
                       let q8 := 6 * (r / q7 ^ 8)
                       have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
                       let q12 := Tropic.Step.one q11
                       let q14 := Slack 700000000
                       let q15 := Tropic.Step.zero q11
                       have q17 := fun (q13 : Tropic.Good q11 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q11 true true q14) (Tropic.Op.ltNot q11 q15 q14) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q11 q14 true q13)
                       have q18 := Tropic.Step.cmp_link q11 (Scale.v root) q14 q12 (@And.right _ _ (@SlackS_cmp _)) q17
                       let q19 := Scale.R.val q7
                       let q20 := q6 - q19
                       let q21 := Tropic.Step.cost q11 q2
                       let q22 := q2 ^ 100
                       let q23 := Tropic.Step.cost q11 (Scale.v root)
                       let q24 := Scale.R.val q3
                       let q25 := q24 ^ 38
                       let q26 := Scale.R.val r / Scale.R.val (q3 ^ 38)
                       let q27 := q24 ^ 37
                       let q28 := Tropic.Op.inv q11 q27
                       let q29 := Scale.R.val r / Scale.R.val (q3 ^ 37)
                       let q30 := Scale.R.val r / Scale.R.val (q7 ^ 8)
                       let q31 := q19 ^ 8
                       let q32 := q2 - q24
                       let q33 := @Tropic.Basis.mk q11 (nat_lit 126843) (@Tropic.fork q11 (nat_lit 13) (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q20) (Tropic.fork q11 1 (fun h => q12) fun h => q21))
                         (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q2) fun h => q22) (Tropic.fork q11 5 (fun h => q6) fun h => q23))) (Tropic.fork q11 9 (Tropic.fork q11 7 (fun h => Scale.v root) (Tropic.fork q11 8 (fun h => q14)
                         fun h => Tropic.Step.cost q11 q14)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => Tropic.Op.sub q11 q2 q14) fun h => Tropic.Op.sub q11 q6 q22) (Tropic.fork q11 12 (fun h => q19) fun h => q24))))
                         (@Tropic.fork q11 (nat_lit 20) (Tropic.fork q11 16 (Tropic.fork q11 14 (fun h => q25) (Tropic.fork q11 15 (fun h => Tropic.Op.inv q11 q25) fun h => Scale.R.val r)) (Tropic.fork q11 18 (Tropic.fork q11 17 (fun h =>
                         q26) fun h => q27) (Tropic.fork q11 19 (fun h => q28) fun h => q29))) (@Tropic.fork q11 (nat_lit 23) (@Tropic.fork q11 (nat_lit 21) (fun (x54 : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
                         (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 6) (Scale.R.val (r / q7 ^ 8))) (Tropic.fork q11 22 (fun h => q30) fun h => Scale.R.val q4 + Scale.R.val q8)) (Tropic.fork q11 25 (Tropic.fork q11 24 (fun h =>
                         Tropic.Op.sub q11 (Scale.R.val q4 + Scale.R.val q8) q29) fun h => q31) (Tropic.fork q11 26 (fun h => Tropic.Op.inv q11 q31) fun h => q32)))))
                       have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q33 1 q12 126843 rfl rfl)
                       have q35 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q34)
                       let q38 := Tropic.Step.two q11
                       let q41 := Q 509999999
                       have q42 := @Iff.mp _ (¬Tropic.Cmp q11 q41 q14 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                       have q43 := Tropic.Mag.ofUnit _ _ q41 _ (Tropic.Mag.negUnit _ _ _ q34)
                       have q46 := fun (q44 : Tropic.Good q11 false false q23) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q44)
                       have q51 := fun (q40 : Tropic.Cmp q11 q38 q23 q12) => have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q33 6 q23 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 1 q12 126843 rfl rfl) q40 q46
                         (Tropic.Mag.twoMark q11 q41) :); have q48 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q33 6 q23 126843 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q43 _ q47) (@Tropic.checked q11 q33 _ 126843 rfl rfl) :);
                         have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q33 8 q14 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 1 q12 126843 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q17 q48 :);
                         have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q33 1 q12 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 8 q14 126843 rfl rfl) q42 q18 _ q49 (@Tropic.checked q11 q33 _ 126843 rfl rfl) :);
                         (Tropic.Mag.finish _ _ q50 :)
                       have q52 := Tropic.Mag.ofUnit _ _ q38 _ (Tropic.Mag.negUnit _ _ _ q34)
                       have q53 := Tropic.spot_intro q11 q33 7 (Scale.v root) 126843 rfl rfl
                       have q54 := Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.cost_ub _ _ q51) q46
                       have q58 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q11 q33 6 q23 126843 rfl rfl) _ _ q53 (Tropic.Step.cost_ub _ _ q51) q46 (Tropic.Mag.rootMark q11 q38)
                       have q64 := fun (q39 : Tropic.Cmp q11 q38 (Tropic.Step.cost q11 q14) q12) => have q55 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.weak q11 q33 q38 q38 _ _ (@Tropic.spot_intro q11 q33 9 _ 126843 rfl rfl) q12 _
                         (Tropic.spot_intro q11 q33 1 q12 126843 rfl rfl) q39 (@Tropic.Step.cmp_link q11 q38 q14 _ (@Tropic.Step.cost_lb q11 q14) q17) (@Tropic.Mag.rootMark q11 q38)) :); have q56 := (Tropic.Mag.forceMark _ _ _ _ _
                         (@Tropic.spot_intro q11 q33 9 _ 126843 rfl rfl) _ q55 (@Tropic.checked q11 q33 _ 126843 rfl rfl) :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _ q53 _ _ (Tropic.spot_intro q11 q33 1 q12 126843 rfl rfl) (@And.left _ _
                         (@SlackS_cmp _)) q54 q56 :); have q59 := (Tropic.Mag.plus _ _ _ _ q52 _ (Tropic.Mag.plus _ _ _ _ q57 _ q58) :); have q60 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q33 6 q23 126843 rfl rfl) _ q59
                         (@Tropic.checked q11 q33 _ 126843 rfl rfl) :); have q61 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q11 q33 6 q23 126843 rfl rfl) q60 :); have q62 := (Tropic.Mag.plus _ _ _ _
                         (Tropic.Mag.ofUnit _ _ q38 _ q34) _ q61 :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q33 1 q12 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 6 q23 126843 rfl rfl) q51 q18 _ q62
                         (@Tropic.checked q11 q33 _ 126843 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :)
                       have q67 := fun (q65 : Tropic.Good q11 false false q21) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q65)
                       have q73 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q11 q33 _ (@Tropic.Lin.radd q11 q33 _ _ (@Tropic.spot_intro q11 q33 10 _ 126843 rfl rfl) q14 _ (Tropic.spot_intro q11 q33 8 q14 126843 rfl rfl) q2 _
                         (Tropic.spot_intro q11 q33 3 q2 126843 rfl rfl) (@Tropic.Op.subRow q11 q2 q14)))
                       have q75 := Tropic.spot_intro q11 q33 10 (Tropic.Op.sub q11 q2 q14) 126843 rfl rfl
                       have q76 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q2 q14) base_cast)
                       have q79 := fun (q72 : ¬Tropic.Cmp q11 q38 q14 q2) => have q74 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q33 3 q2 126843 rfl rfl) q72 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 126843 3))) q74 (Tropic.Pack.spot (Nat.pow 126843 10)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q75 q76) :);
                         (Tropic.Lin.finish q11 q33 true q14 true (Tropic.Pack.spot (Nat.pow 126843 8)) (Tropic.spot_intro q11 q33 8 q14 126843 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 126843 10)) (Tropic.Pack.spot (Nat.pow 126843 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 3)))
                            (Tropic.Pack.spot (Nat.pow 126843 10)))) (Tropic.Lin.plus _ _ _ _ _ q73 _ q77) 0 (@Tropic.checked q11 q33 _ 126843 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q11 q15 q14) (@And.left _ _ (@Slack_growth _))) :)
                       have q80 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q79) q17
                       have q81 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q11 q33 3 q2 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 2 q21 126843 rfl rfl) (Tropic.Step.cost_lb q11 q2) q80 (Tropic.Mag.rootMark q11 q38)
                       have q82 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q33 8 q14 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 3 q2 126843 rfl rfl) (Classical.byContradiction q79) q17 (Tropic.Mag.rootMark q11 q38)
                       have q88 := fun (q37 : Tropic.Cmp q11 q38 q21 q12) => have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q33 2 q21 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 1 q12 126843 rfl rfl) q37 q67
                         (Tropic.Mag.rootMark q11 q38) :); have q69 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q33 2 q21 126843 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q52 _ q68) (@Tropic.checked q11 q33 _ 126843 rfl rfl) :);
                         have q70 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q11 q33 2 q21 126843 rfl rfl) q69 :); have q71 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q11 q33 q38 q38 _ _
                         (@Tropic.spot_intro q11 q33 9 _ 126843 rfl rfl) q14 _ (Tropic.spot_intro q11 q33 8 q14 126843 rfl rfl) (@Tropic.Step.cost_ub q11 q14 q64) (@Tropic.Step.cmp_link q11 q38 q14 _ (@Tropic.Step.cost_lb q11 q14) q17)
                         (Tropic.Mag.rootMark q11 q38)) _ q70 :); have q83 := (Tropic.Mag.plus _ _ _ _ q71 _ (Tropic.Mag.plus _ _ _ _ q81 _ q82) :); have q84 := (Tropic.Mag.forceMark _ _ _ _ _
                         (@Tropic.spot_intro q11 q33 9 _ 126843 rfl rfl) _ q83 (@Tropic.checked q11 q33 _ 126843 rfl rfl) :); have q85 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q33 9 _ 126843 rfl rfl) q84 :);
                         have q86 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q34) _ q85 :); have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q33 1 q12 126843 rfl rfl) _ _
                         (@Tropic.spot_intro q11 q33 9 _ 126843 rfl rfl) q64 q18 _ q86 (@Tropic.checked q11 q33 _ 126843 rfl rfl) :); (Tropic.Mag.finish _ _ q87 :)
                       have q89 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q11 q33 2 q21 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 3 q2 126843 rfl rfl) (Tropic.Step.cost_ub _ _ q88) q67 (Tropic.Mag.twoMark q11 (Scale.v G))
                       have q90 := Tropic.Mag.plus _ _ _ _ q35 _ (@Tropic.Mag.plus q11 q33 _ _ (@Tropic.Mag.weak q11 q33 _ _ _ _ q53 q12 _ (Tropic.spot_intro q11 q33 1 q12 126843 rfl rfl) (@root_le G κ C V f X r Y h) q54
                         (@Tropic.Mag.rootMark q11 _)) _ (@Tropic.Mag.weak q11 q33 _ q38 q23 _ (Tropic.spot_intro q11 q33 6 q23 126843 rfl rfl) _ _ q53 (Tropic.Step.cost_ub _ _ q51) q46 (Tropic.Mag.twoMark q11 (Scale.v G))))
                       have q91 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q33 6 q23 126843 rfl rfl) _ q90 (@Tropic.checked q11 q33 _ 126843 rfl rfl)
                       have q92 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q33 3 q2 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 1 q12 126843 rfl rfl) (@And.right _ _ root_cmp) q80 q91
                       have q93 := Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.plus _ _ _ _ q89 _ q92)
                       have q94 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q33 2 q21 126843 rfl rfl) _ q93 (@Tropic.checked q11 q33 _ 126843 rfl rfl)
                       have q95 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q11 q33 2 q21 126843 rfl rfl) q94
                       have q96 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q11 q33 3 q2 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 2 q21 126843 rfl rfl) (Tropic.Step.cost_lb q11 q2) q80 (Tropic.Mag.twoMark q11 (Scale.v G))
                       have q97 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q34
                       have q98 := Tropic.Mag.plus _ _ _ _ q95 _ q96
                       have q100 := fun (q36 : ¬Tropic.Cmp q11 (Scale.v G) q2 q12) => have q99 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q33 1 q12 126843 rfl rfl) _ _
                         (Tropic.spot_intro q11 q33 3 q2 126843 rfl rfl) q36 q18 _ (Tropic.Mag.plus _ _ _ _ q97 _ q98) (@Tropic.checked q11 q33 _ 126843 rfl rfl) :); (Tropic.Mag.finish _ _ q99 :)
                       have q101 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q33 3 q2 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 1 q12 126843 rfl rfl) (Classical.byContradiction q100) q80 (Tropic.Mag.rootMark q11 (Scale.v G))
                       have q102 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q35 99) _ (Tropic.Mag.times _ _ _ _ q101 100)
                       have q105 := Tropic.spot_intro q11 q33 11 (Tropic.Op.sub q11 q6 q22) 126843 rfl rfl
                       have q106 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q6 q22) cols_cast)
                       have q111 := Tropic.Lin.ofZero _ _ true q22 _ (@Tropic.Lin.rzNeg q11 q33 _ (@Tropic.Lin.radd q11 q33 _ _ q105 q22 _ (Tropic.spot_intro q11 q33 4 q22 126843 rfl rfl) q6 _ (Tropic.spot_intro q11 q33 5 q6 126843 rfl rfl)
                         (@Tropic.Op.subRow q11 q6 q22)))
                       have q113 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q6 q22) cols_cast)
                       have q117 := fun (q115 : Tropic.Good q11 true true q22) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q79) q17 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q11 q2 q22 99 rfl) (@Tropic.Step.sign_zero q11 q22
                         (@Tropic.Step.pow_even q11 q2 q22 50 rfl) q115))
                       have q119 := fun (q110 : ¬Tropic.Cmp q11 q38 q22 q6) => have q112 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q33 5 q6 126843 rfl rfl) q110 :); have q114 := (Tropic.Lin.plus _ _ _ _
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 5))) q112 (Tropic.Pack.spot (Nat.pow 126843 11)) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q105 q113) :);
                         (Tropic.Lin.finish q11 q33 true q22 true (Tropic.Pack.spot (Nat.pow 126843 4)) (Tropic.spot_intro q11 q33 4 q22 126843 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 126843 11)) (Tropic.Pack.spot (Nat.pow 126843 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 5)))
                            (Tropic.Pack.spot (Nat.pow 126843 11)))) (Tropic.Lin.plus _ _ _ _ _ q111 _ q114) 0 (@Tropic.checked q11 q33 _ 126843 rfl rfl) q117 :)
                       have q122 := fun (q120 : Tropic.Good q11 false false q22) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q79) q17 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q11 q2 q22 99 rfl) q120)
                       have q125 := fun (q109 : Tropic.Good q11 true true q6) => have q123 := (Tropic.Step.sign_zero q11 q6 (trop_hnatCast cols) q109 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q119) q122 q123 :)
                       have q127 := fun (q103 : ¬Tropic.Cmp q11 q38 q6 q22) => have q104 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q33 4 q22 126843 rfl rfl) q103 :); have q107 := (Tropic.Lin.plus _ _ _ _
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 4))) q104 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 11))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q105 q106) :); have q108 := (Tropic.Lin.plus _ _ _ _ _
                         (@Tropic.Lin.ofZero q11 q33 _ q6 _ (@Tropic.Lin.radd q11 q33 _ _ (@Tropic.spot_intro q11 q33 11 _ 126843 rfl rfl) q22 _ (Tropic.spot_intro q11 q33 4 q22 126843 rfl rfl) q6 _
                         (Tropic.spot_intro q11 q33 5 q6 126843 rfl rfl) (@Tropic.Op.subRow q11 q6 q22))) _ q107 :);
                         (Tropic.Lin.finish q11 q33 true q6 true (Tropic.Pack.spot (Nat.pow 126843 5)) (Tropic.spot_intro q11 q33 5 q6 126843 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 126843 11)) (Tropic.Pack.spot (Nat.pow 126843 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 4))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 126843 11))))) q108 0 (@Tropic.checked q11 q33 _ 126843 rfl rfl) q125 :)
                       have q128 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q119) q122
                       have q129 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q33 5 q6 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 4 q22 126843 rfl rfl) (Classical.byContradiction q127) q128 (Tropic.Mag.twoMark q11 (Scale.v G))
                       have q130 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q33 _ _ (@Tropic.Mag.ofPow q11 q33 q2 _ (Tropic.spot_intro q11 q33 3 q2 126843 rfl rfl) q22 _
                         (@Tropic.spot_intro q11 q33 4 q22 126843 rfl rfl) 100 rfl q80)) _ q129
                       have q132 := fun (q9 : ¬Tropic.Cmp q11 (Scale.v G) q6 q12) => have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 _ 1 q12 126843 rfl rfl) _ _ (@Tropic.spot_intro q11 _ 5 q6 126843 rfl rfl) q9 q18 _
                         (Tropic.Mag.plus _ _ _ _ q102 _ q130) (@Tropic.checked q11 q33 _ 126843 rfl rfl) :); (Tropic.Mag.finish _ _ q131 :)
                       have q133 := Tropic.Op.impApp _ _ (@Scale.res_approx G q6) (Classical.byContradiction q132)
                       have q134 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v G) q12 q20) (@Iff.refl _) q133
                       have q147 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q11 q33 _ (@Tropic.Mag.ofPow q11 q33 q2 _ (Tropic.spot_intro q11 q33 3 q2 126843 rfl rfl) q22 _
                         (Tropic.spot_intro q11 q33 4 q22 126843 rfl rfl) 100 rfl q80))
                       have q155 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q33 27 q32 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 13 q24 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 3 q2 126843 rfl rfl)
                         (Tropic.Op.subRow q11 q2 q24)
                       have q156 := Tropic.Lin.rzPlus _ _ _ q155 _ (@Tropic.Lin.rzNeg q11 q33 _ (@Tropic.Lin.radd q11 q33 _ _ q75 q14 _ (Tropic.spot_intro q11 q33 8 q14 126843 rfl rfl) q2 _ (Tropic.spot_intro q11 q33 3 q2 126843 rfl rfl)
                         (@Tropic.Op.subRow q11 q2 q14)))
                       have q165 := Tropic.spot_intro q11 q33 16 (Scale.R.val r) 126843 rfl rfl
                       have q169 := fun (q166 : Tropic.Good q11 false false (Scale.R.val r)) => have q167 := (Tropic.Step.of_zero q11 (Scale.R.val r) true q166 :);
                         (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val r)) (¬Tropic.Good q11 true true (Scale.R.val r)) (Tropic.Op.ltNot q11 q15 (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) (Charge.pos
                            (charge h))) q167 :)
                       have q198 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q11 q33 _ _ (@Tropic.spot_intro q11 q33 21 _ 126843 rfl rfl) q30 _ (Tropic.spot_intro q11 q33 22 q30 126843 rfl rfl) 1 6 (@Tropic.Op.scaleMul q11 _ q30 _ 1 6 rfl
                         (@Tropic.Op.castRow q11 6)))
                       have q199 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q33 q26 _ (@Tropic.spot_intro q11 q33 17 q26 126843 rfl rfl) _ _ (@Tropic.spot_intro q11 q33 21 _ 126843 rfl rfl) _ _
                         (@Tropic.spot_intro q11 q33 23 _ 126843 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg q11 q33 _ (@Tropic.Lin.radd q11 q33 _ _ (@Tropic.spot_intro q11 q33 24 _ 126843 rfl rfl) q29 _
                         (Tropic.spot_intro q11 q33 20 q29 126843 rfl rfl) _ _ (@Tropic.spot_intro q11 q33 23 _ 126843 rfl rfl) (@Tropic.Op.subRow q11 _ q29)))
                       have q200 := Tropic.Lin.ofZero _ _ true q29 _ (Tropic.Lin.rzPlus _ _ _ q198 _ q199)
                       have q225 := fun (q223 : ¬Tropic.Good q11 true false (Scale.R.val r)) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val r)) (¬Tropic.Good q11 true true (Scale.R.val r))
                         (Tropic.Op.ltNot q11 q15 (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) (Charge.pos (charge h))) (Tropic.Step.sign_cover _ _ q223)
                       have q244 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q41 _ q34) 763
                       have q248 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q11 q33 q41 _ (@Tropic.Mag.negUnit q11 q33 _ (@Tropic.Mag.ofPow q11 q33 q2 _ (Tropic.spot_intro q11 q33 3 q2 126843 rfl rfl) q22 _
                         (Tropic.spot_intro q11 q33 4 q22 126843 rfl rfl) 100 rfl q80))) 8
                       have q278 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (@Tropic.spot_intro q11 q33 9 _ 126843 rfl rfl)
                       have q291 := Tropic.Mag.plus _ _ _ _ q35 _ (@Tropic.Mag.plus q11 q33 _ _ (@Tropic.Mag.times q11 q33 _ _ (@Tropic.Mag.scaleLB q11 q33 _ q2 _ (Tropic.spot_intro q11 q33 2 q21 126843 rfl rfl)) 100) _
                         (@Tropic.Mag.times q11 q33 _ _ q89 100))
                       have q293 := Tropic.checked q11 q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 126843 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 126843 2)) 100) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 126843 3))
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 2)))) 100))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 126843 3)) 100) (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 126843 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 126843 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 126843 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 5)))))))) 126843 rfl rfl
                       have q295 := fun (q1 : (¬q4 + q8 ≤ r / q3 ^ 37 :)) => have q219 := (fun (q217 : ¬Tropic.Good q11 true false (Tropic.Op.sub q11 (Scale.R.val q4 + Scale.R.val q8) q29)) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _)
                         (@Iff.mpr _ _ (@Tropic.Op.leSub q11 _ q29) (@Tropic.Step.sign_cover q11 _ q217))) :); have q220 := (Tropic.Lin.ofGood _ _ _ q29 _ _ _ (@Tropic.spot_intro q11 q33 24 _ 126843 rfl rfl)
                         (Classical.byContradiction q219) :); have q283 := (fun (q136 : Tropic.Promo q11 true q6 q19) => have q138 := (Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.promo_cmp _ _ _ _ q136) q128 :);
                         have q139 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q11 q33 12 q19 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 25 q31 126843 rfl rfl) _ rfl q138 :); have q140 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _
                         (Tropic.Mag.negUnit _ _ _ q139) :); have q145 := (fun (q143 : Tropic.Good q11 false false q31) => Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.promo_cmp _ _ _ _ q136) q128 (@Iff.mp _ _
                         (@Tropic.Step.pow_zero_link q11 q19 q31 7 rfl) q143) :); have q146 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q33 25 q31 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 1 q12 126843 rfl rfl)
                         (@Scale.R.mod G (q7 ^ 8 :)) q145 (Tropic.Mag.rootMark q11 (Scale.v G)) :); have q148 := (Tropic.Mag.plus _ _ _ _ q146 _ (Tropic.Mag.times _ _ _ _ q147 8) :); have q149 := (Tropic.Mag.plus _ _ _ _ q148 _
                         (@Tropic.Mag.plus q11 q33 _ _ (@Tropic.Mag.times q11 q33 _ _ (@Tropic.Mag.weak q11 q33 _ q38 q22 _ (Tropic.spot_intro q11 q33 4 q22 126843 rfl rfl) q6 _ (Tropic.spot_intro q11 q33 5 q6 126843 rfl rfl)
                         (Classical.byContradiction q119) q122 (Tropic.Mag.twoMark q11 (Scale.v G))) 8) _ (@Tropic.Mag.times q11 q33 _ _ (@Tropic.Mag.weak q11 q33 _ q38 q6 _ (Tropic.spot_intro q11 q33 5 q6 126843 rfl rfl) q19 _
                         (Tropic.spot_intro q11 q33 12 q19 126843 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q136) q128 (Tropic.Mag.twoMark q11 (Scale.v G))) 8)) :); have q151 := (fun (q137 : ¬Tropic.Cmp q11 (Scale.v G) q2 q12) =>
                         have q141 := (Tropic.Mag.plus _ _ _ _ q140 _ (@Tropic.Mag.times q11 q33 _ _ (@Tropic.Mag.strong q11 q33 _ _ q12 _ (Tropic.spot_intro q11 q33 1 q12 126843 rfl rfl) q2 _
                         (Tropic.spot_intro q11 q33 3 q2 126843 rfl rfl) q137 q18) 799) :); have q142 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q97 799) _ q141 :); have q150 := (Tropic.Mag.forceOut _ _ _ _ _ _
                         (Tropic.spot_intro q11 q33 1 q12 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 3 q2 126843 rfl rfl) q137 q18 _ (Tropic.Mag.plus _ _ _ _ q142 _ q149) (@Tropic.checked q11 q33 _ 126843 rfl rfl) :);
                         (Tropic.Mag.finish _ _ q150 :) :); have q152 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q151) :); have q153 := (@Iff.mp _ (¬Tropic.Cmp q11 (Scale.v G) q12 q32)
                         (@Iff.refl _) q152 :); have q164 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q11 q33 _ (@Tropic.Mag.ofInv q11 q33 q31 _ (Tropic.spot_intro q11 q33 25 q31 126843 rfl rfl) _ _
                         (@Tropic.spot_intro q11 q33 26 _ 126843 rfl rfl) rfl q145)) :); have q172 := (fun (q170 : Tropic.Good q11 false false (Tropic.Op.inv q11 q31)) => Tropic.Step.cmp_link _ q38 _ _
                         (Tropic.Step.promo_cmp _ _ _ _ q136) q128 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q11 q19 q31 7 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q11 q31 _ rfl _ _) q170)) :); have q173 := (Tropic.Step.prod_nz q11
                         (Scale.R.val r) (Tropic.Op.inv q11 q31) q30 (Tropic.Op.divRow q11 (Scale.R.val r) q31) q169 q172 :); have q174 := (Tropic.Mag.ofMul _ _ _ _ q165 _ _ (@Tropic.spot_intro q11 q33 26 _ 126843 rfl rfl) _ _
                         (Tropic.spot_intro q11 q33 22 q30 126843 rfl rfl) (Tropic.Op.divRow q11 (Scale.R.val r) q31) q173 :); have q175 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q174) 38 :);
                         have q176 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q164 38) _ q175 :); have q245 := (Tropic.Mag.ofUnit _ _ q41 _ (@Tropic.Mag.negUnit q11 q33 _ (@Tropic.Mag.ofInv q11 q33 q31 _
                         (Tropic.spot_intro q11 q33 25 q31 126843 rfl rfl) _ _ (@Tropic.spot_intro q11 q33 26 _ 126843 rfl rfl) rfl q145)) :); have q246 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q33 q41 _
                         (Tropic.Mag.negUnit _ _ _ q139)) _ q245 :); have q263 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q35 37) _ (@Tropic.Mag.plus q11 q33 _ _ q140 _ q164) :); have q264 := (Tropic.Mag.ofUnit _ _
                         (Scale.v G) _ q174 :); have q270 := (fun (q157 : Tropic.Promo q11 true q14 q24) => have q159 := (Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.promo_cmp _ _ _ _ q157) q17 :); have q160 := (Tropic.Mag.ofPow _ _ _ _
                         (Tropic.spot_intro q11 q33 13 q24 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 14 q25 126843 rfl rfl) _ rfl q159 :); have q161 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q160) :);
                         have q162 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q161 37) _ (@Tropic.Mag.times q11 q33 _ _ q140 38) :); have q163 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q97 30363) _ q162 :);
                         have q177 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q11 q33 13 q24 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 18 q27 126843 rfl rfl) _ rfl q159 :); have q178 := (Tropic.Mag.times _ _ _ _
                         (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q177) 38 :); have q181 := (fun (q179 : Tropic.Good q11 false false q27) => Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.promo_cmp _ _ _ _ q157) q17 (@Iff.mp _ _
                         (@Tropic.Step.pow_zero_link q11 q24 q27 36 rfl) q179) :); have q182 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q11 q33 18 q27 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 19 q28 126843 rfl rfl) rfl q181 :);
                         have q183 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q182) 38 :); have q184 := (Tropic.Mag.plus _ _ _ _ q176 _ (Tropic.Mag.plus _ _ _ _ q178 _ q183) :); have q187 := (fun
                         (q185 : Tropic.Good q11 false false q28) => Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.promo_cmp _ _ _ _ q157) q17 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q11 q24 q27 36 rfl) (@Iff.mp _ _
                         (@Tropic.Step.inv_good q11 q27 q28 rfl _ _) q185)) :); have q188 := (Tropic.Step.prod_nz q11 (Scale.R.val r) q28 q29 (Tropic.Op.divRow q11 (Scale.R.val r) q27) q169 q187 :);
                         have q189 := (Tropic.Mag.ofMul _ _ _ _ q165 _ _ (Tropic.spot_intro q11 q33 19 q28 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 20 q29 126843 rfl rfl) (Tropic.Op.divRow q11 (Scale.R.val r) q27) q188 :);
                         have q190 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q189) :); have q193 := (fun (q191 : Tropic.Good q11 false false q25) => Tropic.Step.cmp_link _ q38 _ _
                         (Tropic.Step.promo_cmp _ _ _ _ q157) q17 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q11 q24 q25 37 rfl) q191) :); have q194 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q33 14 q25 126843 rfl rfl) _ _
                         (Tropic.spot_intro q11 q33 1 q12 126843 rfl rfl) (@Scale.R.mod G (q3 ^ 38 :)) q193 (Tropic.Mag.rootMark q11 (Scale.v G)) :); have q202 := (Tropic.Mag.ofUnit _ _ q41 _ (@Tropic.Mag.negUnit q11 q33 _
                         (@Tropic.Mag.ofInv q11 q33 q25 _ (Tropic.spot_intro q11 q33 14 q25 126843 rfl rfl) _ _ (@Tropic.spot_intro q11 q33 15 _ 126843 rfl rfl) rfl q193)) :); have q205 := (fun (q203 : Tropic.Good q11 false false
                         (Tropic.Op.inv q11 q25)) => Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.promo_cmp _ _ _ _ q157) q17 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q11 q24 q25 37 rfl) (@Iff.mp _ _
                         (@Tropic.Step.inv_good q11 q25 _ rfl _ _) q203)) :); have q206 := (Tropic.Step.prod_nz q11 (Scale.R.val r) (Tropic.Op.inv q11 q25) q26 (Tropic.Op.divRow q11 (Scale.R.val r) q25) q169 q205 :);
                         have q207 := (Tropic.Mag.ofMul _ _ _ _ q165 _ _ (@Tropic.spot_intro q11 q33 15 _ 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 17 q26 126843 rfl rfl) (Tropic.Op.divRow q11 (Scale.R.val r) q25) q206 :);
                         have q208 := (Tropic.Mag.ofUnit _ _ q41 _ q207 :); have q209 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q33 q41 _ (@Tropic.Mag.ofUnit q11 q33 q41 _ q34) _ (@Tropic.Mag.ofUnit q11 q33 q41 _
                         (Tropic.Mag.negUnit _ _ _ q160))) _ (Tropic.Mag.plus _ _ _ _ q202 _ q208) :); have q212 := (fun (q201 : Tropic.Cmp q11 q38 q29 q26) => have q210 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q33 q41 _
                         (@Tropic.Mag.ofUnit q11 q33 q41 _ q177) _ (@Tropic.Mag.ofUnit q11 q33 q41 _ q182)) _ (@Tropic.Mag.plus q11 q33 q41 _ (@Tropic.Mag.ofUnit q11 q33 q41 _ (Tropic.Mag.negUnit _ _ _ q189)) _
                         (@Tropic.Mag.plus q11 q33 q41 _ (@Tropic.Mag.weak q11 q33 q41 q38 q14 _ (Tropic.spot_intro q11 q33 8 q14 126843 rfl rfl) q24 _ (Tropic.spot_intro q11 q33 13 q24 126843 rfl rfl)
                         (Tropic.Step.promo_cmp _ _ _ _ q157) q17 (Tropic.Mag.twoMark q11 q41)) _ (@Tropic.Mag.weak q11 q33 q41 q38 q29 _ (Tropic.spot_intro q11 q33 20 q29 126843 rfl rfl) q26 _
                         (Tropic.spot_intro q11 q33 17 q26 126843 rfl rfl) q201 q188 (Tropic.Mag.twoMark q11 q41)))) :); have q211 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q33 1 q12 126843 rfl rfl) _ _
                         (Tropic.spot_intro q11 q33 8 q14 126843 rfl rfl) q42 q18 _ (Tropic.Mag.plus _ _ _ _ q209 _ q210) (@Tropic.checked q11 q33 _ 126843 rfl rfl) :); (Tropic.Mag.finish _ _ q211 :) :);
                         have q213 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q33 17 q26 126843 rfl rfl) q212 :); have q214 := (Tropic.Lin.plus _ _ _ _ _ q200 (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 126843 17))) q213 :); have q228 := (fun (q226 : ¬Tropic.Good q11 true false q28) => Tropic.Step.promo_sign _ _ _ _ q157 (@Iff.mp _ _ (@Tropic.Step.pow_odd q11 q24 q27 18 rfl _) (@Iff.mp _ _
                         (@Tropic.Step.inv_good q11 q27 q28 rfl _ _) (@Tropic.Step.sign_cover q11 q28 q226))) :); have q229 := (Tropic.Step.prod_sign q11 (Scale.R.val r) q28 q29 (Tropic.Op.divRow q11 (Scale.R.val r) q27) false false
                         (Classical.byContradiction q225) (Classical.byContradiction q228) :); have q231 := (fun (q222 : Tropic.Good q11 true true q29) => Tropic.Step.prod_nz q11 (Scale.R.val r) q28 q29 (Tropic.Op.divRow q11
                         (Scale.R.val r) q27) q169 q187 (Tropic.Step.sign_zero _ _ q229 q222) :); have q233 := (fun (q197 : ¬Tropic.Cmp q11 q38 q29 q30) => have q215 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                         (Tropic.spot_intro q11 q33 22 q30 126843 rfl rfl) q197 :); have q216 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 22))) q215 6 :); have q221 := (Tropic.Lin.plus _ _ _ _ _ q216
                         (Tropic.Pack.spot (Nat.pow 126843 24)) q220 :); (Tropic.Lin.finish q11 q33 true q29 true (Tropic.Pack.spot (Nat.pow 126843 20)) (Tropic.spot_intro q11 q33 20 q29 126843 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 126843 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 126843 22)) 6)))) (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 126843 17)) (Tropic.Pack.spot (Nat.pow 126843 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 23)))) (Tropic.Pack.swap (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 126843 24)) (Tropic.Pack.spot (Nat.pow 126843 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 23))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 126843 17)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 22))) 6) (Tropic.Pack.spot (Nat.pow 126843 24)))) (Tropic.Lin.plus _ _ _ _ _ q214 _ q221) 0
                         (@Tropic.checked q11 q33 _ 126843 rfl rfl) q231 :) :); have q234 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q33 20 q29 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 22 q30 126843 rfl rfl)
                         (Classical.byContradiction q233) q188 (Tropic.Mag.twoMark q11 (Scale.v G)) :); have q235 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q234 38) _ (@Tropic.Mag.times q11 q33 _ _
                         (@Tropic.Mag.weak q11 q33 _ q38 q6 _ (Tropic.spot_intro q11 q33 5 q6 126843 rfl rfl) q19 _ (Tropic.spot_intro q11 q33 12 q19 126843 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q136) q128 (Tropic.Mag.twoMark q11
                         (Scale.v G))) 304) :); have q236 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q33 _ _ (@Tropic.Mag.times q11 q33 _ _ q147 304) _ (@Tropic.Mag.times q11 q33 _ _ (@Tropic.Mag.weak q11 q33 _ q38 q22 _
                         (Tropic.spot_intro q11 q33 4 q22 126843 rfl rfl) q6 _ (Tropic.spot_intro q11 q33 5 q6 126843 rfl rfl) (Classical.byContradiction q119) q122 (Tropic.Mag.twoMark q11 (Scale.v G))) 304)) _ q235 :); have q239 := (fun
                         (q158 : ¬Tropic.Cmp q11 (Scale.v G) q2 q12) => have q195 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q194 37) _ (@Tropic.Mag.times q11 q33 _ _ (@Tropic.Mag.strong q11 q33 _ _ q12 _
                         (Tropic.spot_intro q11 q33 1 q12 126843 rfl rfl) q2 _ (Tropic.spot_intro q11 q33 3 q2 126843 rfl rfl) q158 q18) 30399) :); have q196 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q190 38) _ q195 :);
                         have q237 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q163 _ q184) _ (Tropic.Mag.plus _ _ _ _ q196 _ q236) :); have q238 := (Tropic.Mag.forceOut _ _ _ _ _ _
                         (Tropic.spot_intro q11 q33 1 q12 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 3 q2 126843 rfl rfl) q158 q18 _ q237 (@Tropic.checked q11 q33 _ 126843 rfl rfl) :); (Tropic.Mag.finish _ _ q238 :) :);
                         have q240 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q239) :); have q241 := (@Iff.mp _ (¬Tropic.Cmp q11 (Scale.v G) q12 q32) (@Iff.refl _) q240 :);
                         have q247 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q244 _ q246) _ (@Tropic.Mag.plus q11 q33 q41 _ (@Tropic.Mag.plus q11 q33 q41 _ (@Tropic.Mag.ofUnit q11 q33 q41 _ q174) _
                         (@Tropic.Mag.ofUnit q11 q33 q41 _ q177)) _ (@Tropic.Mag.plus q11 q33 q41 _ (@Tropic.Mag.ofUnit q11 q33 q41 _ q182) _ (@Tropic.Mag.ofUnit q11 q33 q41 _ (Tropic.Mag.negUnit _ _ _ q189)))) :);
                         have q249 := (Tropic.Mag.plus _ _ _ _ q248 _ (@Tropic.Mag.plus q11 q33 q41 _ (@Tropic.Mag.times q11 q33 q41 _ (@Tropic.Mag.strong q11 q33 q41 q41 q12 _ (Tropic.spot_intro q11 q33 1 q12 126843 rfl rfl) q14 _
                         (Tropic.spot_intro q11 q33 8 q14 126843 rfl rfl) q42 q18) 762) _ (@Tropic.Mag.times q11 q33 q41 _ (@Tropic.Mag.weak q11 q33 q41 q38 q14 _ (Tropic.spot_intro q11 q33 8 q14 126843 rfl rfl) q24 _
                         (Tropic.spot_intro q11 q33 13 q24 126843 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q157) q17 (Tropic.Mag.twoMark q11 q41)) 763)) :); have q253 := (fun (q243 : Tropic.Cmp q11 q38 q24 q2) =>
                         have q250 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q33 q41 _ (@Tropic.Mag.times q11 q33 q41 _ (@Tropic.Mag.weak q11 q33 q41 q38 q24 _ (Tropic.spot_intro q11 q33 13 q24 126843 rfl rfl) q2 _
                         (Tropic.spot_intro q11 q33 3 q2 126843 rfl rfl) q243 q159 (Tropic.Mag.twoMark q11 q41)) 800) _ (@Tropic.Mag.times q11 q33 q41 _ (@Tropic.Mag.weak q11 q33 q41 q38 q22 _
                         (Tropic.spot_intro q11 q33 4 q22 126843 rfl rfl) q6 _ (Tropic.spot_intro q11 q33 5 q6 126843 rfl rfl) (Classical.byContradiction q119) q122 (Tropic.Mag.twoMark q11 q41)) 8)) _ (@Tropic.Mag.plus q11 q33 q41 _
                         (@Tropic.Mag.weak q11 q33 q41 q38 q29 _ (Tropic.spot_intro q11 q33 20 q29 126843 rfl rfl) q30 _ (Tropic.spot_intro q11 q33 22 q30 126843 rfl rfl) (Classical.byContradiction q233) q188 (Tropic.Mag.twoMark q11 q41)) _
                         (@Tropic.Mag.times q11 q33 q41 _ (@Tropic.Mag.weak q11 q33 q41 q38 q6 _ (Tropic.spot_intro q11 q33 5 q6 126843 rfl rfl) q19 _ (Tropic.spot_intro q11 q33 12 q19 126843 rfl rfl)
                         (Tropic.Step.promo_cmp _ _ _ _ q136) q128 (Tropic.Mag.twoMark q11 q41)) 8)) :); have q251 := (Tropic.Mag.plus _ _ _ _ q247 _ (Tropic.Mag.plus _ _ _ _ q249 _ q250) :); have q252 := (Tropic.Mag.forceOut _ _ _ _ _ _
                         (Tropic.spot_intro q11 q33 1 q12 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 8 q14 126843 rfl rfl) q42 q18 _ q251 (@Tropic.checked q11 q33 _ 126843 rfl rfl) :); (Tropic.Mag.finish _ _ q252 :) :);
                         have q254 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q33 3 q2 126843 rfl rfl) q253 :); have q259 := (fun (q242 : ¬Tropic.Promo q11 false q24 q32) =>
                         have q255 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q33 27 q32 126843 rfl rfl) q242 :); have q256 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 3))) q254
                         (Tropic.Pack.spot (Nat.pow 126843 27)) q255 :); have q257 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q33 _ q24 _ (@Tropic.Lin.rzNeg q11 q33 _ q155)) _ q256 :); (Tropic.Lin.finish q11 q33 true q24 true
                         (Tropic.Pack.spot (Nat.pow 126843 13)) (Tropic.spot_intro q11 q33 13 q24 126843 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 126843 27))
                         (Tropic.Pack.spot (Nat.pow 126843 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 3))) (Tropic.Pack.spot
                         (Nat.pow 126843 27)))) q257 0 (@Tropic.checked q11 q33 _ 126843 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q157) :) :); have q260 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q259) :);
                         have q261 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q33 _ _ (@Tropic.Mag.times q11 q33 _ _ (@Tropic.Mag.strong q11 q33 _ _ q32 _ (Tropic.spot_intro q11 q33 27 q32 126843 rfl rfl) q12 _
                         (Tropic.spot_intro q11 q33 1 q12 126843 rfl rfl) q241 (Tropic.Step.cmp_link _ q38 _ _ q260 q159)) 36) _ (@Tropic.Mag.times q11 q33 _ _ (@Tropic.Mag.scaleLB q11 q33 _ q2 _
                         (Tropic.spot_intro q11 q33 2 q21 126843 rfl rfl)) 800)) _ (@Tropic.Mag.plus q11 q33 _ _ (@Tropic.Mag.times q11 q33 _ _ q89 800) _ (Tropic.Mag.times _ _ _ _ q147 8)) :); have q262 := (Tropic.Mag.plus _ _ _ _
                         (@Tropic.Mag.plus q11 q33 _ _ (@Tropic.Mag.times q11 q33 _ _ (@Tropic.Mag.weak q11 q33 _ q38 q24 _ (Tropic.spot_intro q11 q33 13 q24 126843 rfl rfl) q32 _ (Tropic.spot_intro q11 q33 27 q32 126843 rfl rfl) q260 q159
                         (Tropic.Mag.twoMark q11 (Scale.v G))) 37) _ (@Tropic.Mag.times q11 q33 _ _ (@Tropic.Mag.weak q11 q33 _ q38 q22 _ (Tropic.spot_intro q11 q33 4 q22 126843 rfl rfl) q6 _ (Tropic.spot_intro q11 q33 5 q6 126843 rfl rfl)
                         (Classical.byContradiction q119) q122 (Tropic.Mag.twoMark q11 (Scale.v G))) 8)) _ (@Tropic.Mag.plus q11 q33 _ _ q234 _ (@Tropic.Mag.times q11 q33 _ _ (@Tropic.Mag.weak q11 q33 _ q38 q6 _
                         (Tropic.spot_intro q11 q33 5 q6 126843 rfl rfl) q19 _ (Tropic.spot_intro q11 q33 12 q19 126843 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q136) q128 (Tropic.Mag.twoMark q11 (Scale.v G))) 8)) :);
                         have q265 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q177 :); have q266 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q182 :); have q267 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q264 _ q265) _
                         (Tropic.Mag.plus _ _ _ _ q266 _ q190) :); have q268 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q263 _ q267) _ (Tropic.Mag.plus _ _ _ _ q261 _ q262) :); have q269 := (Tropic.Mag.forceOut _ _ _ _ _ _
                         (Tropic.spot_intro q11 q33 27 q32 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 1 q12 126843 rfl rfl) q241 (Tropic.Step.cmp_link _ q38 _ _ q260 q159) _ q268 (@Tropic.checked q11 q33 _ 126843 rfl rfl) :);
                         (Tropic.Mag.finish _ _ q269 :) :); have q271 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q33 13 q24 126843 rfl rfl) q270 :); have q272 := (Tropic.Lin.plus _ _ _ _ _
                         (Tropic.Lin.ofZero _ _ true q14 _ q156) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 13))) q271 :); have q276 := (fun (q154 : ¬Tropic.Promo q11 true q14 q32) => have q273 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                         (Tropic.spot_intro q11 q33 27 q32 126843 rfl rfl) q154 :); have q274 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 27))) q273 (Tropic.Pack.spot (Nat.pow 126843 10))
                         (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q75 q76) :); (Tropic.Lin.finish q11 q33 true q14 true (Tropic.Pack.spot (Nat.pow 126843 8)) (Tropic.spot_intro q11 q33 8 q14 126843 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 126843 27)) (Tropic.Pack.spot (Nat.pow 126843 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 3)))) (Tropic.Pack.swap
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 126843 10)) (Tropic.Pack.spot (Nat.pow 126843 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 3)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 126843 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 27))) (Tropic.Pack.spot (Nat.pow 126843 10)))) (Tropic.Lin.plus _ _ _ _ _ q272 _ q274) 0
                         (@Tropic.checked q11 q33 _ 126843 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q11 q15 q14) (@And.left _ _ (@Slack_growth _))) :) :); have q277 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q276) :);
                         have q279 := (Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q11 q33 8 q14 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 27 q32 126843 rfl rfl) q277 q17 (Tropic.Mag.twoMark q11 (Scale.v G)) :);
                         have q280 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q11 q33 _ q38 _ _ (@Tropic.spot_intro q11 q33 9 _ 126843 rfl rfl) q14 _ (Tropic.spot_intro q11 q33 8 q14 126843 rfl rfl) (@Tropic.Step.cost_ub q11 q14 q64)
                         (@Tropic.Step.cmp_link q11 q38 q14 _ (@Tropic.Step.cost_lb q11 q14) q17) (Tropic.Mag.twoMark q11 (Scale.v G))) _ q279 :); have q281 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q35 _ q278) _ q280 :);
                         have q282 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q33 27 q32 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 1 q12 126843 rfl rfl) q153 (Tropic.Step.cmp_link _ q38 _ _ q277 q17) _ q281
                         (@Tropic.checked q11 q33 _ 126843 rfl rfl) :); (Tropic.Mag.finish _ _ q282 :) :); have q284 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q33 12 q19 126843 rfl rfl) q283 :); have q289 := (fun
                         (q135 : ¬Tropic.Promo q11 true q6 q20) => have q285 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q33 0 q20 126843 rfl rfl) q135 :); have q286 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 126843 12))) q284 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 0))) q285 :); have q287 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q33 _ q6 _
                         (@Tropic.Lin.radd q11 q33 q20 _ (@Tropic.spot_intro q11 q33 0 q20 126843 rfl rfl) q19 _ (@Tropic.spot_intro q11 q33 12 q19 126843 rfl rfl) q6 _ (Tropic.spot_intro q11 q33 5 q6 126843 rfl rfl)
                         (@Tropic.Op.subRow q11 q6 q19))) _ q286 :); (Tropic.Lin.finish q11 q33 true q6 true (Tropic.Pack.spot (Nat.pow 126843 5)) (Tropic.spot_intro q11 q33 5 q6 126843 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 126843 0)) (Tropic.Pack.spot (Nat.pow 126843 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 126843 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 126843 0))))) q287 0 (@Tropic.checked q11 q33 _ 126843 rfl rfl) q125 :) :); have q290 := (Tropic.Step.promo_cmp _ _ _ _
                         (Classical.byContradiction q289) :); have q292 := (Tropic.Mag.plus _ _ _ _ q291 _ (@Tropic.Mag.plus q11 q33 _ _ q147 _ (@Tropic.Mag.plus q11 q33 _ _ (@Tropic.Mag.weak q11 q33 _ q38 q22 _
                         (Tropic.spot_intro q11 q33 4 q22 126843 rfl rfl) q6 _ (Tropic.spot_intro q11 q33 5 q6 126843 rfl rfl) (Classical.byContradiction q119) q122 (Tropic.Mag.twoMark q11 (Scale.v G))) _
                         (@Tropic.Mag.weak q11 q33 _ q38 q6 _ (Tropic.spot_intro q11 q33 5 q6 126843 rfl rfl) q20 _ (Tropic.spot_intro q11 q33 0 q20 126843 rfl rfl) q290 q128 (Tropic.Mag.twoMark q11 (Scale.v G))))) :);
                         have q294 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q33 0 q20 126843 rfl rfl) _ _ (Tropic.spot_intro q11 q33 1 q12 126843 rfl rfl) q134 (Tropic.Step.cmp_link _ q38 _ _ q290 q128) _ q292 q293 :);
                         (Tropic.Mag.finish _ _ q294 :)
                       exact Classical.byContradiction q295)
  unfold g at v
  linarith only [k a b,k b c,k c d,k d a,k a c,k b d,v,d6]

theorem printed : Raw f Z r := by
  exact ⟨p.mass,p.big,h.charge.pos,h.charge.pays,p.legal,p.unit,p.reads,
    h.print_signal p, fun S _ => h.print_growth p S, fun _ => h.print_gate p,
    fun S _ => h.print_perm p S, fun a b c d ad bd _ dd m => by
      obtain ⟨S,T,A,B,rfl,rfl,rfl,rfl,e⟩ := as_shape ad bd dd m
      exact h.print_rect p e⟩

end Good

theorem raw (coarse : ledgerD ≤ G) (go : Gossip V) (np : NoPort V)
    (f : File) :
    ∃ (W : C.Obj) (Z : Cube W) (r : G.R), Stack V W ∧ Raw f Z r := by
  obtain ⟨X,r,h⟩ := charge coarse go np f
  obtain ⟨Y,g⟩ := play h go
  obtain ⟨W,Z,p⟩ := g.render
  exact ⟨W,Z,r,p.stack,g.printed p⟩
