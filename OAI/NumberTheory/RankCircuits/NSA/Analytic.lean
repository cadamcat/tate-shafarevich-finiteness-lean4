-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.NSA.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

def hexp (x : ℝˢ) : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => Real.exp (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty x) (fixed ℝ) (by
                              (set_option backward.isDefEq.respectTransparency false in
                               have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2
                                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Real.exp ρ.2) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q6 :)
                               exact Transfer.doneClose _ _ q8))
def hlog (x : ℝˢ) : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => Real.log (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty x) (fixed ℝ) (by
                              (set_option backward.isDefEq.respectTransparency false in
                               have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2
                                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Real.log ρ.2) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q6 :)
                               exact Transfer.doneClose _ _ q8))

scoped notation "ℂˢ" => fixed Complex

@[coe] def hcOfReal (x : ℝˢ) : ℂˢ := Transfer.Prog.read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℂ) (fun ρ => Complex.ofReal (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty x) (fixed ℂ) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q4 (@Transfer.tr_std q1 Type ℂ) :);
                                            (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q6 :)
                                          exact Transfer.doneClose _ _ q8))
instance : CoeHTCT ℝˢ ℂˢ := ⟨hcOfReal⟩

abbrev hcOfRealHom : ℝˢ →+* ℂˢ where
  toFun := hcOfReal
  map_zero' := by (suffices q0 : @Eq ℂ (@Complex.ofReal (@OfNat.ofNat ℝ (nat_lit 0) (@Zero.toOfNat0 ℝ Real.semiring.toAddZeroClass.toZero))) (@OfNat.ofNat ℂ (nat_lit 0) (@Zero.toOfNat0 ℂ Complex.instSemiring.toAddZeroClass.toZero)) from (by
                      set_option backward.isDefEq.respectTransparency false in
                      have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : @Rep q1 (fixed ℝ) (fun i => ℝ) 0 q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ q2
                        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q4 (@Transfer.tr_std q1 Type ℂ) :); (Transfer.doneBase q1 _ q5 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q6 :)
                      have q9 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                      have q10 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q9 (@Transfer.tr_std ShelfModel.Stage.first ℝ 0)
                      have q11 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q8) _ q10
                      have q12 := Transfer.tr_eq _ _ (hcOfReal 0) _ _ _ q11 (@Transfer.tr_std ShelfModel.Stage.first ℂ 0)
                      exact Transfer.finish _ _ q12 (fun (q13 : ShelfModel.Sample) => q0))); simp
  map_one' := by (suffices q0 : @Eq ℂ (@Complex.ofReal (@OfNat.ofNat ℝ (nat_lit 1) (@One.toOfNat1 ℝ Real.semiring.toMonoidWithZero.toMulOneClass.toOne))) (@OfNat.ofNat ℂ (nat_lit 1)
                    (@One.toOfNat1 ℂ Complex.instSemiring.toMonoidWithZero.toMulOneClass.toOne)) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : @Rep q1 (fixed ℝ) (fun i => ℝ) 1 q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ q2
                       (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q4 (@Transfer.tr_std q1 Type ℂ) :); (Transfer.doneBase q1 _ q5 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q6 :)
                     have q9 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                     have q10 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q9 (@Transfer.tr_std ShelfModel.Stage.first ℝ 1)
                     have q11 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q8) _ q10
                     have q12 := Transfer.tr_eq _ _ (hcOfReal 1) _ _ _ q11 (@Transfer.tr_std ShelfModel.Stage.first ℂ 1)
                     exact Transfer.finish _ _ q12 (fun (q13 : ShelfModel.Sample) => q0))); simp
  map_add' := by (suffices q0 : ∀ (x : ℝ), ∀ (y : ℝ), @Eq ℂ (@Complex.ofReal (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ Real.semiring.toAdd) x y)) (@HAdd.hAdd ℂ ℂ ℂ (@instHAdd ℂ Complex.instSemiring.toAdd) (Complex.ofReal x) (Complex.ofReal y)) from
                    (by
                     set_option backward.isDefEq.respectTransparency false in
                     let q2 := fixed ℝ
                     have q48 := fun (q1 : Obj.El q2) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q3.stage q1 q4) => have q31 := (fun (q24 : ShelfModel.Stage) => have q29 := (fun (q25 : ShelfModel.Sample → ℝ)
                       (q26 : Rep q24 q1 q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ q1 _ q25 (@Transfer.Prog.models_empty q24) q26 :); have q28 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _
                       (fixed ℂ) _ q27 (@Transfer.tr_std q24 Type ℂ) :); (Transfer.doneBase q24 _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 Type ℝ) q29 :) :); have q46 := (fun (q6 : Obj.El q2) (q7 : Reidx q3.stage)
                       (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q7.stage q6 q8) => have q17 := (fun (q10 : ShelfModel.Stage) => have q15 := (fun (q11 : ShelfModel.Sample → ℝ) (q12 : Rep q10 (q1 + q6) q11) =>
                       have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ (q1 + q6) _ q11 (@Transfer.Prog.models_empty q10) q12 :); have q14 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q13
                       (@Transfer.tr_std q10 Type ℂ) :); (Transfer.doneBase q10 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type ℝ) q15 :) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ q1 _
                       (fun i => q4 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ q6 _ q8 q18 q9 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
                       (@instAddHy._proof_1 ℝ Real.semiring.toAdd q1 q6) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ (q1 + q6) _ (fun i => q4 (q7.run i) + q8 i) (@Transfer.Prog.models_empty q7.stage) q20 :);
                       have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q17) _ q21 :); have q23 := (@instAddHy._proof_1 ℂ Complex.instSemiring.toAdd (hcOfReal q1) (hcOfReal q6) :);
                       have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q31) _ q18 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℂ) (fixed ℂ) _ (hcOfReal q1) _ (fun i => Complex.ofReal (q4 (q7.run i)))
                       (@Transfer.Prog.models_empty q7.stage) q32 :); have q41 := (fun (q34 : ShelfModel.Stage) => have q39 := (fun (q35 : ShelfModel.Sample → ℝ) (q36 : Rep q34 q6 q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ =>
                       ℝ) q2 _ q6 _ q35 (@Transfer.Prog.models_empty q34) q36 :); have q38 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q37 (@Transfer.tr_std q34 Type ℂ) :);
                       (Transfer.doneBase q34 _ q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 Type ℝ) q39 :) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ q6 _ q8
                       (@Transfer.Prog.models_empty q7.stage) q9 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℂ) (fixed ℂ) _ (hcOfReal q6) _
                       (fun i => Complex.ofReal (q8 i)) q33 q43 :); (Transfer.tr_eq _ _ (hcOfReal (q1 + q6)) _ _ _ q22 (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q44) :) :);
                       (@Transfer.tr_all q3.stage q2 (fun i => ℝ) (fun y => hcOfReal (q1 + y) = hcOfReal q1 + hcOfReal y) (fun i y => Complex.ofReal (q4 i + y) = Complex.ofReal (q4 i) + Complex.ofReal y)
                          (@Transfer.tr_std q3.stage Type ℝ) q46 :)
                     have q49 := Transfer.tr_all _ _ (fun x => ∀ (y : Obj.El q2), hcOfReal (x + y) = hcOfReal x + hcOfReal y) (fun i x => ∀ (y : ℝ), Complex.ofReal (x + y) = Complex.ofReal x + Complex.ofReal y)
                       (@Transfer.tr_std ShelfModel.Stage.first Type ℝ) q48
                     exact Transfer.finish _ _ q49 (fun (q50 : ShelfModel.Sample) => q0))); simp
  map_mul' := by (suffices q0 : ∀ (x : ℝ), ∀ (y : ℝ), @Eq ℂ (@Complex.ofReal (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ Real.semiring.toMonoidWithZero.toMulOneClass.toMul) x y)) (@HMul.hMul ℂ ℂ ℂ
                    (@instHMul ℂ Complex.instSemiring.toMonoidWithZero.toMulOneClass.toMul) (Complex.ofReal x) (Complex.ofReal y)) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     let q2 := fixed ℝ
                     have q48 := fun (q1 : Obj.El q2) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q3.stage q1 q4) => have q31 := (fun (q24 : ShelfModel.Stage) => have q29 := (fun (q25 : ShelfModel.Sample → ℝ)
                       (q26 : Rep q24 q1 q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ q1 _ q25 (@Transfer.Prog.models_empty q24) q26 :); have q28 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _
                       (fixed ℂ) _ q27 (@Transfer.tr_std q24 Type ℂ) :); (Transfer.doneBase q24 _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 Type ℝ) q29 :) :); have q46 := (fun (q6 : Obj.El q2) (q7 : Reidx q3.stage)
                       (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q7.stage q6 q8) => have q17 := (fun (q10 : ShelfModel.Stage) => have q15 := (fun (q11 : ShelfModel.Sample → ℝ) (q12 : Rep q10 (q1 * q6) q11) =>
                       have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ (q1 * q6) _ q11 (@Transfer.Prog.models_empty q10) q12 :); have q14 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q13
                       (@Transfer.tr_std q10 Type ℂ) :); (Transfer.doneBase q10 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type ℝ) q15 :) :);
                       have q18 := (@instMulHy._proof_1 ℝ Real.semiring.toMonoidWithZero.toMulOneClass.toMul q1 q6 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ q1 _ (fun i => q4 (q7.run i))
                       (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ q6 _ q8 q19 q9 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ (q1 * q6) _
                       (fun i => q4 (q7.run i) * q8 i) (@Transfer.Prog.models_empty q7.stage) (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q20) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q17) _ q21 :);
                       have q23 := (@instMulHy._proof_1 ℂ Complex.instSemiring.toMonoidWithZero.toMulOneClass.toMul (hcOfReal q1) (hcOfReal q6) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q31) _ q19 :);
                       have q33 := (Transfer.Prog.models_push _ (fun ρ => ℂ) (fixed ℂ) _ (hcOfReal q1) _ (fun i => Complex.ofReal (q4 (q7.run i))) (@Transfer.Prog.models_empty q7.stage) q32 :); have q41 := (fun (q34 : ShelfModel.Stage) =>
                       have q39 := (fun (q35 : ShelfModel.Sample → ℝ) (q36 : Rep q34 q6 q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ q6 _ q35 (@Transfer.Prog.models_empty q34) q36 :); have q38 := (Transfer.Prog.fits _
                       (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q37 (@Transfer.tr_std q34 Type ℂ) :); (Transfer.doneBase q34 _ q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 Type ℝ) q39 :) :);
                       have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ q6 _ q8 (@Transfer.Prog.models_empty q7.stage) q9 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q42 :);
                       have q44 := (Transfer.Prog.models_push _ (fun ρ => ℂ) (fixed ℂ) _ (hcOfReal q6) _ (fun i => Complex.ofReal (q8 i)) q33 q43 :); (Transfer.tr_eq _ _ (hcOfReal (q1 * q6)) _ _ _ q22
                       (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q44) :) :); (@Transfer.tr_all q3.stage q2 (fun i => ℝ) (fun y => hcOfReal (q1 * y) = hcOfReal q1 * hcOfReal y) (fun i y => Complex.ofReal (q4 i * y) = Complex.ofReal
                                                                              (q4 i) * Complex.ofReal y) (@Transfer.tr_std q3.stage Type ℝ) q46 :)
                     have q49 := Transfer.tr_all _ _ (fun x => ∀ (y : Obj.El q2), hcOfReal (x * y) = hcOfReal x * hcOfReal y) (fun i x => ∀ (y : ℝ), Complex.ofReal (x * y) = Complex.ofReal x * Complex.ofReal y)
                       (@Transfer.tr_std ShelfModel.Stage.first Type ℝ) q48
                     exact Transfer.finish _ _ q49 (fun (q50 : ShelfModel.Sample) => q0))); simp

def hre (x : ℂˢ) : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × ℂ) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).re) (Transfer.Prog.push PUnit.{1} (fun ρ => ℂ) (fixed ℂ) Transfer.Prog.empty x) (fixed ℝ) (by
                             (set_option backward.isDefEq.respectTransparency false in
                              have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℂ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℂ) (fixed ℂ) _ x _ q2
                                (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.re) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℂ) q6 :)
                              exact Transfer.doneClose _ _ q8))
def him (x : ℂˢ) : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × ℂ) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).im) (Transfer.Prog.push PUnit.{1} (fun ρ => ℂ) (fixed ℂ) Transfer.Prog.empty x) (fixed ℝ) (by
                             (set_option backward.isDefEq.respectTransparency false in
                              have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℂ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℂ) (fixed ℂ) _ x _ q2
                                (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.im) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℂ) q6 :)
                              exact Transfer.doneClose _ _ q8))
def hiComplex : ℂˢ := std Complex.I
def hconj (x : ℂˢ) : ℂˢ := Transfer.Prog.read ((_ : PUnit.{1}) × ℂ) (fun ρ => ℂ) (fun ρ => DFunLike.coe (starRingEnd ℂ) (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℂ) (fixed ℂ) Transfer.Prog.empty x) (fixed ℂ) (by
                               (set_option backward.isDefEq.respectTransparency false in
                                have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℂ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℂ) (fixed ℂ) _ x _ q2
                                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => DFunLike.coe (starRingEnd ℂ) ρ.2) _ (fixed ℂ) _ q4 (@Transfer.tr_std q1 Type ℂ) :);
                                  (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℂ) q6 :)
                                exact Transfer.doneClose _ _ q8))

def hnorm {α : Type u} [Norm α] (x : Hy α) : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × α) (fun ρ => ℝ) (fun ρ => ‖(delta% ρ.2)‖) (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) (fixed ℝ) (by
                                                       (set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qi1
                                                        have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2
                                                          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ‖ρ.2‖) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :);
                                                          (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q6 :)
                                                        exact Transfer.doneClose _ _ q8))

def hcexp (x : ℂˢ) : ℂˢ := Transfer.Prog.read ((_ : PUnit.{1}) × ℂ) (fun ρ => ℂ) (fun ρ => Complex.exp (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℂ) (fixed ℂ) Transfer.Prog.empty x) (fixed ℂ) (by
                               (set_option backward.isDefEq.respectTransparency false in
                                have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℂ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℂ) (fixed ℂ) _ x _ q2
                                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.exp ρ.2) _ (fixed ℂ) _ q4 (@Transfer.tr_std q1 Type ℂ) :); (Transfer.doneBase q1 _ q5 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℂ) q6 :)
                                exact Transfer.doneClose _ _ q8))
def hclog (x : ℂˢ) : ℂˢ := Transfer.Prog.read ((_ : PUnit.{1}) × ℂ) (fun ρ => ℂ) (fun ρ => Complex.log (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℂ) (fixed ℂ) Transfer.Prog.empty x) (fixed ℂ) (by
                               (set_option backward.isDefEq.respectTransparency false in
                                have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℂ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℂ) (fixed ℂ) _ x _ q2
                                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.log ρ.2) _ (fixed ℂ) _ q4 (@Transfer.tr_std q1 Type ℂ) :); (Transfer.doneBase q1 _ q5 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℂ) q6 :)
                                exact Transfer.doneClose _ _ q8))

instance : SMul ℝˢ ℂˢ := ⟨fun x y => Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℂ) (fun ρ => ℂ) (fun ρ => (delta% (delta% ρ.1).2) • (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℂ) (fixed ℂ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty x) y) (fixed ℂ) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → ℂ) (q5 : Rep q1 y q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℂ) (fixed ℂ) _ y _ q4 q6 q5 :);
                                            have q8 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => ρ.1.2 • ρ.2) _ (fixed ℂ) _ q7 (@Transfer.tr_std q1 Type ℂ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                            (@Transfer.tr_std q1 Type ℂ) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q11 :)
                                          exact Transfer.doneClose _ _ q13))⟩

instance : Algebra ℝˢ ℂˢ where
  algebraMap := hcOfRealHom
  commutes' _ _ := mul_comm _ _
  smul_def' := by (suffices q0 : ∀ (r : ℝ), ∀ (x : ℂ), @Eq ℂ (r • x) (@HMul.hMul ℂ ℂ ℂ (@instHMul ℂ Complex.instSemiring.toMonoidWithZero.toMulOneClass.toMul) (Complex.ofReal r) x) from (by
                      set_option backward.isDefEq.respectTransparency false in
                      let q6 := fixed ℂ
                      have q41 := fun (q1 : Obj.El (fixed ℝ)) (q2 : Reidx ShelfModel.Stage.first) (q3 : ShelfModel.Sample → ℝ) (q4 : Rep q2.stage q1 q3) => have q34 := (fun (q27 : ShelfModel.Stage) => have q32 := (fun
                        (q28 : ShelfModel.Sample → ℝ) (q29 : Rep q27 q1 q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q1 _ q28 (@Transfer.Prog.models_empty q27) q29 :); have q31 := (Transfer.Prog.fits _ (fun ρ =>
                        ℂ) (fun ρ => Complex.ofReal ρ.2) _ q6 _ q30 (@Transfer.tr_std q27 Type ℂ) :); (Transfer.doneBase q27 _ q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 Type ℝ) q32 :) :); have q39 := (fun
                        (q5 : Obj.El q6) (q7 : Reidx q2.stage) (q8 : ShelfModel.Sample → ℂ) (q9 : Rep q7.stage q5 q8) => have q22 := (fun (q10 : ShelfModel.Stage) => have q20 := (fun (q11 : ShelfModel.Sample → ℝ) (q12 : Rep q10 q1 q11) =>
                        have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q1 _ q11 (@Transfer.Prog.models_empty q10) q12 :); have q18 := (fun (q13 : ShelfModel.Sample → ℂ) (q14 : Rep q10 q5 q13) =>
                        have q16 := (Transfer.Prog.models_push _ (fun ρ => ℂ) q6 _ q5 _ q13 q15 q14 :); have q17 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => ρ.1.2 • ρ.2) _ q6 _ q16 (@Transfer.tr_std q10 Type ℂ) :);
                        (Transfer.doneBase q10 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type ℂ) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type ℝ) q20 :) :);
                        have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q1 _ (fun i => q3 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q4 q7) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                        ℂ) q6 _ q5 _ q8 q23 q9 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q24 :); have q26 := (@instMulHy._proof_1 ℂ Complex.instSemiring.toMonoidWithZero.toMulOneClass.toMul
                        (DFunLike.coe hcOfRealHom q1) q5 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q34) _ q23 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℂ) q6 _ (DFunLike.coe hcOfRealHom q1) _
                        (fun i => Complex.ofReal (q3 (q7.run i))) (@Transfer.Prog.models_empty q7.stage) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℂ) q6 _ q5 _ q8 q36 q9 :); (Transfer.tr_eq _ _ _ _ _ _ q25
                        (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q37) :) :); (@Transfer.tr_all q2.stage q6 (fun i => ℂ) (fun x => q1 • x = DFunLike.coe hcOfRealHom q1 * x) (fun i x => q3 i • x = Complex.ofReal (q3 i) * x)
                                                                               (@Transfer.tr_std q2.stage Type ℂ) q39 :)
                      have q42 := Transfer.tr_all _ _ (fun r => ∀ (x : Obj.El q6), r • x = DFunLike.coe hcOfRealHom r * x) (fun i r => ∀ (x : ℂ), r • x = Complex.ofReal r * x) (@Transfer.tr_std ShelfModel.Stage.first Type ℝ) q41
                      exact Transfer.finish _ _ q42 (fun (q43 : ShelfModel.Sample) => q0))); intro x y; exact Algebra.smul_def x y

@[simp] theorem halgebraMap_complex (x : ℝˢ) : algebraMap ℝˢ ℂˢ x = ↑x := rfl

@[simp, norm_cast] theorem hcOfReal_inj {x y : ℝˢ} : (x : ℂˢ) = ↑y ↔ x=y := by
  (suffices q0 : ∀ {x y : ℝ}, Complex.ofReal x = Complex.ofReal y ↔ x = y from (by
      set_option backward.isDefEq.respectTransparency false in
      have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q6 x q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q7 (@Transfer.Prog.models_empty q6) q8 :);
        have q10 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q9 (@Transfer.tr_std q6 Type ℂ) :); (Transfer.doneBase q6 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type ℝ) q11 :)
      have q23 := fun (q16 : ShelfModel.Stage) => have q21 := (fun (q17 : ShelfModel.Sample → ℝ) (q18 : Rep q16 y q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q17 (@Transfer.Prog.models_empty q16) q18 :);
        have q20 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q19 (@Transfer.tr_std q16 Type ℂ) :); (Transfer.doneBase q16 _ q20 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type ℝ) q21 :)
      have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q14 :); have q31 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 y q4) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q4
        (@Transfer.Prog.models_empty q1) q5 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q23) _ q24 :); have q26 := (Transfer.tr_eq _ _ (hcOfReal x) (hcOfReal y) _ _ q15 q25 :);
        have q27 := (Transfer.tr_iff _ _ _ _ q26 (Transfer.tr_eq _ _ _ _ _ _ q3 q5) :); have q29 := (fun (q28 : ShelfModel.Sample) => @q0 (q2 q28) (q4 q28) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q27 q29) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q33 :)
      exact Transfer.doneClose _ _ q35); clear x y; intro x y)
  simp

@[simp, norm_cast] theorem hcOfReal_zero :
    hcOfReal 0 = 0 := by (suffices q0 : Complex.ofReal 0 = 0 from (by
                             set_option backward.isDefEq.respectTransparency false in
                             have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : @Rep q1 (fixed ℝ) (fun i => ℝ) 0 q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ q2
                               (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q4 (@Transfer.tr_std q1 Type ℂ) :); (Transfer.doneBase q1 _ q5 :) :);
                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q6 :)
                             have q9 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                             have q10 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q9 (@Transfer.tr_std ShelfModel.Stage.first ℝ 0)
                             have q11 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q8) _ q10
                             have q12 := Transfer.tr_eq _ _ (hcOfReal 0) _ _ _ q11 (@Transfer.tr_std ShelfModel.Stage.first ℂ 0)
                             exact Transfer.finish _ _ q12 (fun (q13 : ShelfModel.Sample) => q0))); simp

@[simp, norm_cast] theorem hcOfReal_one :
    hcOfReal 1 = 1 := by (suffices q0 : Complex.ofReal 1 = 1 from (by
                             set_option backward.isDefEq.respectTransparency false in
                             have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : @Rep q1 (fixed ℝ) (fun i => ℝ) 1 q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ q2
                               (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q4 (@Transfer.tr_std q1 Type ℂ) :); (Transfer.doneBase q1 _ q5 :) :);
                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q6 :)
                             have q9 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                             have q10 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q9 (@Transfer.tr_std ShelfModel.Stage.first ℝ 1)
                             have q11 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q8) _ q10
                             have q12 := Transfer.tr_eq _ _ (hcOfReal 1) _ _ _ q11 (@Transfer.tr_std ShelfModel.Stage.first ℂ 1)
                             exact Transfer.finish _ _ q12 (fun (q13 : ShelfModel.Sample) => q0))); simp

@[simp, norm_cast] theorem hcOfReal_ofNat (n : ℕ) [n.AtLeastTwo] :
    hcOfReal (ofNat(n)) = ofNat(n) := by (suffices q0 : Complex.ofReal (Nat.cast n) = Nat.cast n from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1
                                             have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : @Rep q1 (fixed ℝ) (fun i => ℝ) (OfNat.ofNat n) q2) => have q4 := (Transfer.Prog.models_push _
                                               (fun ρ => ℝ) (fixed ℝ) _ (OfNat.ofNat n) _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q4
                                               (@Transfer.tr_std q1 Type ℂ) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q6 :)
                                             have q9 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                             have q10 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast n)
                                             have q11 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (OfNat.ofNat n) _ (fun i => Nat.cast n) q9 q10
                                             have q12 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q8) _ q11
                                             have q13 := @Transfer.tr_std ShelfModel.Stage.first ℂ (Nat.cast n)
                                             have q14 := Transfer.tr_eq _ _ (hcOfReal (OfNat.ofNat n)) _ _ _ q12 q13
                                             exact Transfer.finish _ _ q14 (fun (q15 : ShelfModel.Sample) => q0))); simp

@[simp, norm_cast] theorem hcOfReal_natCast (n : ℕ) :
    hcOfReal ↑n = ↑n := by (suffices q0 : Complex.ofReal (Nat.cast n) = Nat.cast n from (by
                               set_option backward.isDefEq.respectTransparency false in
                               have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 (I := fixed ℝ) (α := fun (i : ShelfModel.Sample) => ℝ) (Nat.cast n) q2) =>
                                 have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Nat.cast n) _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _
                                 (fixed ℂ) _ q4 (@Transfer.tr_std q1 Type ℂ) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q6 :)
                               have q9 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                               have q10 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast n)
                               have q11 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Nat.cast n) _ (fun i => Nat.cast n) q9 q10
                               have q12 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q8) _ q11
                               have q13 := @Transfer.tr_std ShelfModel.Stage.first ℂ (Nat.cast n)
                               have q14 := Transfer.tr_eq _ _ (hcOfReal (Nat.cast n)) _ _ _ q12 q13
                               exact Transfer.finish _ _ q14 (fun (q15 : ShelfModel.Sample) => q0))); simp

@[simp, norm_cast] theorem hcOfReal_hnatCast (n : ℕˢ) :
    hcOfReal ↑n = ↑n := by (suffices q0 : ∀ (n : ℕ), Complex.ofReal (Nat.cast n) = Nat.cast n from (by
                               set_option backward.isDefEq.respectTransparency false in
                               have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q4 (I := fixed ℝ) (α := fun (i : ShelfModel.Sample) => ℝ) (hnatCast n) q5) =>
                                 have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ q5 (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _
                                 (fixed ℂ) _ q7 (@Transfer.tr_std q4 Type ℂ) :); (Transfer.doneBase q4 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type ℝ) q9 :)
                               have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                 (hnatCast n) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q14 :);
                                 have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℂ Complex.instNatCast n) _ q12 :); have q17 := (Transfer.tr_eq _ _ (hcOfReal (hnatCast n)) (hnatCast n) _ _ q15 q16 :);
                                 have q19 := (Transfer.finish _ _ q17 (fun (q18 : ShelfModel.Sample) => q0 (q2 q18)) :); (Transfer.doneBase q1 _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :)
                               exact Transfer.doneClose _ _ q22); clear n; intro n); simp

@[simp, norm_cast] theorem hcOfReal_intCast (n : ℤ) :
    hcOfReal ↑n = ↑n := by (suffices q0 : Complex.ofReal (Int.cast n) = Int.cast n from (by
                               set_option backward.isDefEq.respectTransparency false in
                               have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 (I := fixed ℝ) (α := fun (i : ShelfModel.Sample) => ℝ) (Int.cast n) q2) =>
                                 have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Int.cast n) _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _
                                 (fixed ℂ) _ q4 (@Transfer.tr_std q1 Type ℂ) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q6 :)
                               have q9 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                               have q10 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Int.cast n)
                               have q11 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Int.cast n) _ (fun i => Int.cast n) q9 q10
                               have q12 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q8) _ q11
                               have q13 := @Transfer.tr_std ShelfModel.Stage.first ℂ (Int.cast n)
                               have q14 := Transfer.tr_eq _ _ (hcOfReal (Int.cast n)) _ _ _ q12 q13
                               exact Transfer.finish _ _ q14 (fun (q15 : ShelfModel.Sample) => q0))); simp

@[simp, norm_cast] theorem hcOfReal_hintCast (n : ℤˢ) :
    hcOfReal ↑n = ↑n := by (suffices q0 : ∀ (n : ℤ), Complex.ofReal (Int.cast n) = Int.cast n from (by
                               set_option backward.isDefEq.respectTransparency false in
                               have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q4 (I := fixed ℝ) (α := fun (i : ShelfModel.Sample) => ℝ) (hintCast n) q5) =>
                                 have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast n) _ q5 (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _
                                 (fixed ℂ) _ q7 (@Transfer.tr_std q4 Type ℂ) :); (Transfer.doneBase q4 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type ℝ) q9 :)
                               have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 n q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ n _ q2
                                 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast n) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                 (hintCast n) _ (fun i => Int.cast (q2 i)) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q14 :);
                                 have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℂ Complex.instIntCast n) _ q12 :); have q17 := (Transfer.tr_eq _ _ (hcOfReal (hintCast n)) (hintCast n) _ _ q15 q16 :);
                                 have q19 := (Transfer.finish _ _ q17 (fun (q18 : ShelfModel.Sample) => q0 (q2 q18)) :); (Transfer.doneBase q1 _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q20 :)
                               exact Transfer.doneClose _ _ q22); clear n; intro n); simp

@[simp, norm_cast] theorem hcOfReal_ratCast (n : ℚ) :
    hcOfReal ↑n = ↑n := by (suffices q0 : Complex.ofReal (Rat.cast n) = Rat.cast n from (by
                               set_option backward.isDefEq.respectTransparency false in
                               have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 (I := fixed ℝ) (α := fun (i : ShelfModel.Sample) => ℝ) (Rat.cast n) q2) =>
                                 have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Rat.cast n) _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _
                                 (fixed ℂ) _ q4 (@Transfer.tr_std q1 Type ℂ) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q6 :)
                               have q9 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                               have q10 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Rat.cast n)
                               have q11 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Rat.cast n) _ (fun i => Rat.cast n) q9 q10
                               have q12 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q8) _ q11
                               have q13 := @Transfer.tr_std ShelfModel.Stage.first ℂ (Rat.cast n)
                               have q14 := Transfer.tr_eq _ _ (hcOfReal (Rat.cast n)) _ _ _ q12 q13
                               exact Transfer.finish _ _ q14 (fun (q15 : ShelfModel.Sample) => q0))); simp

@[simp, norm_cast] theorem hcOfReal_hratCast (n : ℚˢ) :
    hcOfReal ↑n = ↑n := by (suffices q0 : ∀ (n : ℚ), Complex.ofReal (Rat.cast n) = Rat.cast n from (by
                               set_option backward.isDefEq.respectTransparency false in
                               have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q4 (I := fixed ℝ) (α := fun (i : ShelfModel.Sample) => ℝ) (hratCast n) q5) =>
                                 have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hratCast n) _ q5 (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _
                                 (fixed ℂ) _ q7 (@Transfer.tr_std q4 Type ℂ) :); (Transfer.doneBase q4 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type ℝ) q9 :)
                               have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → ℚ) (q3 : Rep q1 n q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℚ) (fixed ℚ) _ n _ q2
                                 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hratCast._proof_1 ℝ Real.instRatCast n) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                 (hratCast n) _ (fun i => Rat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q14 :);
                                 have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hratCast._proof_1 ℂ Complex.instRatCast n) _ q12 :); have q17 := (Transfer.tr_eq _ _ (hcOfReal (hratCast n)) (hratCast n) _ _ q15 q16 :);
                                 have q19 := (Transfer.finish _ _ q17 (fun (q18 : ShelfModel.Sample) => q0 (q2 q18)) :); (Transfer.doneBase q1 _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℚ) q20 :)
                               exact Transfer.doneClose _ _ q22); clear n; intro n); simp

@[simp, norm_cast] theorem hcOfReal_add (x y : ℝˢ) :
    hcOfReal (x + y) = (x : ℂˢ) + ↑y := by (suffices q0 : ∀ (x y : ℝ), Complex.ofReal (x + y) = Complex.ofReal x + Complex.ofReal y from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q6 (x + y) q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                 (x + y) _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q9 (@Transfer.tr_std q6 Type ℂ) :);
                                                 (Transfer.doneBase q6 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type ℝ) q11 :)
                                               have q19 := @instAddHy._proof_1 ℂ Complex.instAdd (hcOfReal x) (hcOfReal y)
                                               have q27 := fun (q20 : ShelfModel.Stage) => have q25 := (fun (q21 : ShelfModel.Sample → ℝ) (q22 : Rep q20 x q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q21
                                                 (@Transfer.Prog.models_empty q20) q22 :); have q24 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q23 (@Transfer.tr_std q20 Type ℂ) :);
                                                 (Transfer.doneBase q20 _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type ℝ) q25 :)
                                               have q37 := fun (q30 : ShelfModel.Stage) => have q35 := (fun (q31 : ShelfModel.Sample → ℝ) (q32 : Rep q30 y q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q31
                                                 (@Transfer.Prog.models_empty q30) q32 :); have q34 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q33 (@Transfer.tr_std q30 Type ℂ) :);
                                                 (Transfer.doneBase q30 _ q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 Type ℝ) q35 :)
                                               have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2
                                                 (@Transfer.Prog.models_empty q1) q3 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q27) _ q14 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℂ) (fixed ℂ) _
                                                 (hcOfReal x) _ (fun i => Complex.ofReal (q2 i)) (@Transfer.Prog.models_empty q1) q28 :); have q45 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 y q4) =>
                                                 have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q4 q14 q5 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd x y) _ q15 :);
                                                 have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (x + y) _ (fun i => q2 i + q4 i) (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
                                                 (Transfer.doneClose _ _ q13) _ q17 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q4 (@Transfer.Prog.models_empty q1) q5 :);
                                                 have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q37) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℂ) (fixed ℂ) _ (hcOfReal y) _ (fun i => Complex.ofReal
                                                 (q4 i)) q29 q39 :); have q41 := (Transfer.tr_eq _ _ (hcOfReal (x + y)) _ _ _ q18 (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q40) :); have q43 := (fun (q42 : ShelfModel.Sample) => q0 (q2 q42)
                                                 (q4 q42) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q41 q43) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q45 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q47 :)
                                               exact Transfer.doneClose _ _ q49); clear x y; intro x y); simp

@[simp, norm_cast] theorem hcOfReal_mul (x y : ℝˢ) :
    hcOfReal (x * y) = (x : ℂˢ) * ↑y := by (suffices q0 : ∀ (x y : ℝ), Complex.ofReal (x * y) = Complex.ofReal x * Complex.ofReal y from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q6 (x * y) q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                 (x * y) _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q9 (@Transfer.tr_std q6 Type ℂ) :);
                                                 (Transfer.doneBase q6 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type ℝ) q11 :)
                                               have q19 := @instMulHy._proof_1 ℂ Complex.instMul (hcOfReal x) (hcOfReal y)
                                               have q27 := fun (q20 : ShelfModel.Stage) => have q25 := (fun (q21 : ShelfModel.Sample → ℝ) (q22 : Rep q20 x q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q21
                                                 (@Transfer.Prog.models_empty q20) q22 :); have q24 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q23 (@Transfer.tr_std q20 Type ℂ) :);
                                                 (Transfer.doneBase q20 _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type ℝ) q25 :)
                                               have q37 := fun (q30 : ShelfModel.Stage) => have q35 := (fun (q31 : ShelfModel.Sample → ℝ) (q32 : Rep q30 y q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q31
                                                 (@Transfer.Prog.models_empty q30) q32 :); have q34 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q33 (@Transfer.tr_std q30 Type ℂ) :);
                                                 (Transfer.doneBase q30 _ q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 Type ℝ) q35 :)
                                               have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2
                                                 (@Transfer.Prog.models_empty q1) q3 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q27) _ q14 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℂ) (fixed ℂ) _
                                                 (hcOfReal x) _ (fun i => Complex.ofReal (q2 i)) (@Transfer.Prog.models_empty q1) q28 :); have q45 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 y q4) =>
                                                 have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q4 q14 q5 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul x y) _ q15 :);
                                                 have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (x * y) _ (fun i => q2 i * q4 i) (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
                                                 (Transfer.doneClose _ _ q13) _ q17 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q4 (@Transfer.Prog.models_empty q1) q5 :);
                                                 have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q37) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℂ) (fixed ℂ) _ (hcOfReal y) _ (fun i => Complex.ofReal
                                                 (q4 i)) q29 q39 :); have q41 := (Transfer.tr_eq _ _ (hcOfReal (x * y)) _ _ _ q18 (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q40) :); have q43 := (fun (q42 : ShelfModel.Sample) => q0 (q2 q42)
                                                 (q4 q42) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q41 q43) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q45 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q47 :)
                                               exact Transfer.doneClose _ _ q49); clear x y; intro x y); simp

@[simp, norm_cast] theorem hcOfReal_sub (x y : ℝˢ) :
    hcOfReal (x - y) = (x : ℂˢ) - ↑y := by (suffices q0 : ∀ (x y : ℝ), Complex.ofReal (x - y) = Complex.ofReal x - Complex.ofReal y from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q6 (x - y) q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                 (x - y) _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q9 (@Transfer.tr_std q6 Type ℂ) :);
                                                 (Transfer.doneBase q6 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type ℝ) q11 :)
                                               have q19 := @instSubHy._proof_1 ℂ Complex.instSub (hcOfReal x) (hcOfReal y)
                                               have q27 := fun (q20 : ShelfModel.Stage) => have q25 := (fun (q21 : ShelfModel.Sample → ℝ) (q22 : Rep q20 x q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q21
                                                 (@Transfer.Prog.models_empty q20) q22 :); have q24 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q23 (@Transfer.tr_std q20 Type ℂ) :);
                                                 (Transfer.doneBase q20 _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type ℝ) q25 :)
                                               have q37 := fun (q30 : ShelfModel.Stage) => have q35 := (fun (q31 : ShelfModel.Sample → ℝ) (q32 : Rep q30 y q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q31
                                                 (@Transfer.Prog.models_empty q30) q32 :); have q34 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q33 (@Transfer.tr_std q30 Type ℂ) :);
                                                 (Transfer.doneBase q30 _ q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 Type ℝ) q35 :)
                                               have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2
                                                 (@Transfer.Prog.models_empty q1) q3 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q27) _ q14 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℂ) (fixed ℂ) _
                                                 (hcOfReal x) _ (fun i => Complex.ofReal (q2 i)) (@Transfer.Prog.models_empty q1) q28 :); have q45 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 y q4) =>
                                                 have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q4 q14 q5 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub x y) _ q15 :);
                                                 have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (x - y) _ (fun i => q2 i - q4 i) (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
                                                 (Transfer.doneClose _ _ q13) _ q17 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q4 (@Transfer.Prog.models_empty q1) q5 :);
                                                 have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q37) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℂ) (fixed ℂ) _ (hcOfReal y) _ (fun i => Complex.ofReal
                                                 (q4 i)) q29 q39 :); have q41 := (Transfer.tr_eq _ _ (hcOfReal (x - y)) _ _ _ q18 (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q40) :); have q43 := (fun (q42 : ShelfModel.Sample) => q0 (q2 q42)
                                                 (q4 q42) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q41 q43) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q45 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q47 :)
                                               exact Transfer.doneClose _ _ q49); clear x y; intro x y); simp

@[simp, norm_cast] theorem hcOfReal_div (x y : ℝˢ) :
    hcOfReal (x / y) = (x : ℂˢ) / ↑y := by (suffices q0 : ∀ (x y : ℝ), Complex.ofReal (x / y) = Complex.ofReal x / Complex.ofReal y from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q6 (x / y) q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                 (x / y) _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q9 (@Transfer.tr_std q6 Type ℂ) :);
                                                 (Transfer.doneBase q6 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type ℝ) q11 :)
                                               have q14 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv x y
                                               have q19 := @instDivHy._proof_1 ℂ Complex.instDivInvMonoid.toDiv (hcOfReal x) (hcOfReal y)
                                               have q27 := fun (q20 : ShelfModel.Stage) => have q25 := (fun (q21 : ShelfModel.Sample → ℝ) (q22 : Rep q20 x q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q21
                                                 (@Transfer.Prog.models_empty q20) q22 :); have q24 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q23 (@Transfer.tr_std q20 Type ℂ) :);
                                                 (Transfer.doneBase q20 _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type ℝ) q25 :)
                                               have q37 := fun (q30 : ShelfModel.Stage) => have q35 := (fun (q31 : ShelfModel.Sample → ℝ) (q32 : Rep q30 y q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q31
                                                 (@Transfer.Prog.models_empty q30) q32 :); have q34 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q33 (@Transfer.tr_std q30 Type ℂ) :);
                                                 (Transfer.doneBase q30 _ q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 Type ℝ) q35 :)
                                               have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2
                                                 (@Transfer.Prog.models_empty q1) q3 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q27) _ q15 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℂ) (fixed ℂ) _
                                                 (hcOfReal x) _ (fun i => Complex.ofReal (q2 i)) (@Transfer.Prog.models_empty q1) q28 :); have q45 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 y q4) =>
                                                 have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q4 q15 q5 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (x / y) _ (fun i => q2 i / q4 i)
                                                 (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q16) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q17 :);
                                                 have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _
                                                 (Transfer.doneClose _ _ q37) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℂ) (fixed ℂ) _ (hcOfReal y) _ (fun i => Complex.ofReal (q4 i)) q29 q39 :);
                                                 have q41 := (Transfer.tr_eq _ _ (hcOfReal (x / y)) _ _ _ q18 (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q40) :); have q43 := (fun (q42 : ShelfModel.Sample) => q0 (q2 q42) (q4 q42) :);
                                                 (Transfer.doneBase q1 _ (Transfer.finish _ _ q41 q43) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q45 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q47 :)
                                               exact Transfer.doneClose _ _ q49); clear x y; intro x y); simp

@[simp, norm_cast] theorem hcOfReal_neg (x : ℝˢ) :
    hcOfReal (-x) = -(x : ℂˢ) := by (suffices q0 : ∀ (x : ℝ), Complex.ofReal (-x) = -Complex.ofReal x from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q4 (-x) q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (-x) _ q5
                                          (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q7 (@Transfer.tr_std q4 Type ℂ) :);
                                          (Transfer.doneBase q4 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type ℝ) q9 :)
                                        have q16 := @instNegHy._proof_1 ℂ Complex.instNeg (hcOfReal x)
                                        have q24 := fun (q17 : ShelfModel.Stage) => have q22 := (fun (q18 : ShelfModel.Sample → ℝ) (q19 : Rep q17 x q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q18
                                          (@Transfer.Prog.models_empty q17) q19 :); have q21 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q20 (@Transfer.tr_std q17 Type ℂ) :);
                                          (Transfer.doneBase q17 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type ℝ) q22 :)
                                        have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2
                                          (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg x) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                          (fixed ℝ) _ (-x) _ (fun i => -q2 i) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q14 :);
                                          have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q12 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℂ) (fixed ℂ) _ (hcOfReal x) _ (fun i => Complex.ofReal (q2 i))
                                          (@Transfer.Prog.models_empty q1) q25 :); have q27 := (Transfer.tr_eq _ _ (hcOfReal (-x)) _ _ _ q15 (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q26) :); have q29 := (Transfer.finish _ _ q27 (fun
                                          (q28 : ShelfModel.Sample) => q0 (q2 q28)) :); (Transfer.doneBase q1 _ q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q30 :)
                                        exact Transfer.doneClose _ _ q32); clear x; intro x); simp

@[simp, norm_cast] theorem hcOfReal_pow (x : ℝˢ) (n : ℕ) :
    hcOfReal (x^n) = (x : ℂˢ)^n := by (suffices q0 : ∀ (x : ℝ), Complex.ofReal (x ^ n) = Complex.ofReal x ^ n from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : (Rep q4 (x ^ n) q5 :)) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                            (x ^ n :) _ q5 (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q7 (@Transfer.tr_std q4 Type ℂ) :);
                                            (Transfer.doneBase q4 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type ℝ) q9 :)
                                          have q12 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow n x
                                          have q16 := @instNPowHy._proof_1 ℂ Complex.instSemiring.toNPow n (hcOfReal x)
                                          have q24 := fun (q17 : ShelfModel.Stage) => have q22 := (fun (q18 : ShelfModel.Sample → ℝ) (q19 : Rep q17 x q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q18
                                            (@Transfer.Prog.models_empty q17) q19 :); have q21 := (Transfer.Prog.fits _ (fun ρ => ℂ) (fun ρ => Complex.ofReal ρ.2) _ (fixed ℂ) _ q20 (@Transfer.tr_std q17 Type ℂ) :);
                                            (Transfer.doneBase q17 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type ℝ) q22 :)
                                          have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (x ^ n :) _ (fun i => q2 i ^ n :) (@Transfer.Prog.models_empty q1)
                                            (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q13) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q14 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _
                                            (Transfer.doneClose _ _ q24) _ q13 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℂ) (fixed ℂ) _ (hcOfReal x) _ (fun i => Complex.ofReal (q2 i)) (@Transfer.Prog.models_empty q1) q25 :);
                                            have q27 := (Transfer.tr_eq _ _ (hcOfReal (x ^ n) :) _ _ _ q15 (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q26) :); have q29 := (Transfer.finish _ _ q27 (fun (q28 : ShelfModel.Sample) => q0
                                            (q2 q28)) :); (Transfer.doneBase q1 _ q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q30 :)
                                          exact Transfer.doneClose _ _ q32); clear x; intro x); simp

end OAI.NumberTheory.RankCircuits.NSA
