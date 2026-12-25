-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Stalls

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open NSA HX Growth ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
namespace Run
variable (z : Run)

open Filter HX.Obj
variable [PrismAPI] [z.toPlayhouse.OffBook]
variable {s t : Slot} {x y : ℝˢ} {A : z.Col}

variable [z.Starry] [Spectrum.WAPI]

open scoped Classical in
/-- Section to slot with coefficient action. Totalized compatibly with `Legal`.
 Uses pair relation as graph (`ribbon_graph`). The `cast_mark` law is then our tool
 for checking laws of operations. -/
def castLine (s : Slot) (x : ℝˢ) (A : z.Col) : z.V x ⟶ₕ z.X s :=
  if h : z.Lamp s ∧ z.cfg.Strip x ∧ z.Handy A then
    (z.ribbon s x s.mu A).toHom (z.ribbon_graph h.1 h.2.1 h.2.2)
  else 0

lemma legal_castLine : Legal z.castLine := by unfold castLine; (set_option backward.isDefEq.respectTransparency false in
                                                                rename_i qi1 qi2 qi3 qi4
                                                                let q6 := internalSpace Dyn
                                                                let q10 := fixed ℝ
                                                                let q15 := z.toPlayhouse
                                                                let q16 := Playhouse.Col q15
                                                                let q26 := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 ≤ ρ.2
                                                                have q50 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℝ)))
                                                                let q59 := Playhouse.high q15
                                                                let q60 := q59.k
                                                                let q61 := q59.L
                                                                let q62 : (Hy ℝ) := hnatCast q59.n
                                                                let q68 := fun (ρ : PUnit.{1}) => StationField
                                                                have q69 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : (_ : Sigma q68) × Type) × Type) × Type)))
                                                                let q82 := sheets z
                                                                let q83 := q82.toChassis
                                                                let q84 := q83.G
                                                                let q85 := Chassis.sigX q83
                                                                let q86 := Chassis.C q83
                                                                let q131 := q86.zoneSpace
                                                                have q137 := fun (q132 : Slot) (q133 : NSA.Obj.El q10) (q134 : NSA.Obj.El q16) (q135 : Lamp z q132 ∧ Params.Strip (cfg z) q133 ∧ Playhouse.Handy q15 q134) =>
                                                                  @ribbon_graph _ qi1 qi2 _ _ _ qi3 (@And.left _ _ q135) (And.left (@And.right _ _ q135)) (And.right (@And.right _ _ q135)) qi4
                                                                let q184 := Space.hom q6 q131
                                                                exact fun (q1 : Probe) => have q186 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : Plot q4) => have q183 := (fun (q7 : Probe)
                                                                  (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El q10) (q11 : Plot q9) => have q181 := (fun (q12 : Probe) (q13 : NSA.Obj.El (Arr q12.obj q7.obj))
                                                                  (q14 : NSA.Obj.El q12.obj → NSA.Obj.El q16) (q17 : Plot q14) => have q18 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q12 :);
                                                                  have q20 := (fun (q19 : NSA.Obj.El q12.obj) => Slot.t._proof_1 (q4 (ieval q8 (ieval q13 q19))) :); have q21 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q12)
                                                                  (plot_id q12) :); have q22 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q12) q21 :); have q23 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q18 (Plot.app
                                                                  (Plot.asLegal q5 q12) q22) :); have q24 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.t (q4 (ieval q8 (ieval q13 i)))) q18
                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q20 q23) :); have q25 := (@legal_auto _ _ _ (NSA.instAllLegalEl q10) (Playhouse.master q15) q12 :);
                                                                  have q27 := (Transfer.Prog.plot_readProp _ q26 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q24 q25) :); have q30 := (fun (q28 : NSA.Obj.El q12.obj) => HB.b._proof_1 (Slot.I (q4
                                                                  (ieval q8 (ieval q13 q28)))) :); have q32 := (fun (q31 : NSA.Obj.El q12.obj) => Slot.I._proof_1 (q4 (ieval q8 (ieval q13 q31))) :); have q33 := (@Transfer.Prog.plot_push _ _
                                                                  (fun ρ => Band) _ _ (fun i => Slot.I (q4 (ieval q8 (ieval q13 i)))) q18 (@Transfer.Prog.plot_read _ _ _ _ _ _ q32 q23) :); have q34 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                                  ℝ) _ _ (fun i => Slot.b (q4 (ieval q8 (ieval q13 i)))) q18 (@Transfer.Prog.plot_read _ _ _ _ _ _ q30 q33) :); have q35 := (Transfer.Prog.plot_readProp _ q26
                                                                  (Transfer.Prog.plot_push _ (fun ρ => ℝ) q34 q25) :); have q38 := (fun (q36 : NSA.Obj.El q12.obj) => @instInvHy._proof_1 ℝ Real.instInv (Slot.a (q4 (ieval q8
                                                                  (ieval q13 q36)))) :); have q41 := (fun (q39 : NSA.Obj.El q12.obj) => HB.a._proof_1 (Slot.I (q4 (ieval q8 (ieval q13 q39)))) :); have q42 := (@Transfer.Prog.plot_push _ _
                                                                  (fun ρ => ℝ) _ _ (fun i => Slot.a (q4 (ieval q8 (ieval q13 i)))) q18 (@Transfer.Prog.plot_read _ _ _ _ _ _ q41 q33) :); have q43 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                  ℝ) q18 (@Transfer.Prog.plot_read _ _ _ _ _ _ q38 q42) :); have q44 := (Transfer.Prog.plot_readProp _ q26 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q43 q25) :);
                                                                  have q45 := (Plot.app (Plot.app (legal_and q12) q27) (Plot.app (Plot.app (legal_and q12) q35) q44) :); have q46 := (@Plot.app _ _ _ _ _ _ _ _ (legal_and q12) (fun i =>
                                                                  Playhouse.Spot q15 (q4 (ieval q8 (ieval q13 i)))) q45 :); have q47 := (@legal_auto _ _ _ (NSA.instAllLegalEl q10) (Playhouse.bar q15) q12 :);
                                                                  have q48 := (Transfer.Prog.plot_readProp _ q26 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q24 q47) :); have q49 := (@Plot.app _ _ _ _ _ _ _ _ (legal_and q12) (fun i => Lamp z
                                                                  (q4 (ieval q8 (ieval q13 i)))) (Plot.app q46 q48) :); have q51 := (@legal_auto _ _ _ q50 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q10 Transfer.Prog.empty 0) q12 :);
                                                                  have q52 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q51 (Plot.app (Plot.asLegal q11 q12) q21) :); have q53 := (Plot.app (legal_and q12)
                                                                  (Transfer.Prog.plot_readProp _ q26 q52) :); have q54 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q18 (Plot.app (Plot.asLegal q11 q12) q21) :); have q55 := (@legal_auto _ _ _
                                                                  (NSA.instAllLegalEl q10) ((cfg z).bar) q12 :); have q56 := (Transfer.Prog.plot_readProp _ q26 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q54 q55) :);
                                                                  have q57 := (@Plot.app _ _ _ _ _ _ _ _ (legal_and q12) (fun i => Params.Strip (cfg z) (q9 (ieval q13 i))) (Plot.app q53 q56) :); have q64 := (fun
                                                                  (q58 : NSA.Obj.El q12.obj) => @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.total (q14 q58)) q62 :); have q67 := (fun (q65 : NSA.Obj.El q12.obj) =>
                                                                  @NF.total._proof_1 q60 q61 q61 (NF.Gal q60) (q14 q65) :); have q70 := (@legal_auto _ _ _ q69 (Transfer.Prog.push ((_ : (_ : Sigma q68) × Type) × Type) (fun ρ => Type)
                                                                  (GermKit.U.standard Type) (Transfer.Prog.push ((_ : Sigma q68) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push (Sigma q68) (fun ρ => Type)
                                                                  (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} q68 (fixed StationField) Transfer.Prog.empty q60) (NF.Gal q60)) q61) q61) q12 :);
                                                                  have q71 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.2 ρ.1.1.1.2.K) q70 q17 :); have q72 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i =>
                                                                  NF.total (q14 i)) q18 (@Transfer.Prog.plot_read _ _ _ _ _ _ q67 q71) :); have q73 := (@legal_auto _ _ _ (NSA.instAllLegalEl q10) q62 q12 :);
                                                                  have q74 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q64 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q72 q73) :); have q75 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _
                                                                  (fun i => Params.priceB q59 (q14 i)) q18 q74 :); have q76 := (Transfer.Prog.plot_readProp _ q26 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q75 q25) :);
                                                                  have q77 := (@Plot.app _ _ _ _ _ _ _ _ q57 (fun i => Playhouse.Handy q15 (q14 i)) q76 :); have q130 := (fun (q78 : Probe) (q79 : NSA.Obj.El (Arr q78.obj q12.obj))
                                                                  (q80 : ∀ (j : NSA.Obj.El q78.obj), Lamp z (q4 (ieval q8 (ieval q13 (ieval q79 j)))) ∧ Params.Strip (cfg z) (q9 (ieval q13 (ieval q79 j))) ∧ Playhouse.Handy q15 (q14
                                                                  (ieval q79 j))) (q81 : Plot q80) => have q87 := (@legal_auto _ _ _ (@instAllLegalSubtype _ _ _ (@NSA.instAllLegalEl _) _) (Chassis.w q83) q78 :); have q88 := (Plot.app
                                                                  (@legal_ieval_const q78.obj q12.obj q79 q78) (plot_id q78) :); have q89 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q78) q88 :); have q90 := (Plot.app
                                                                  (@Sheets.legal_v true q82 q78) (Plot.app (Plot.asLegal q11 q78) q89) :); have q91 := (Plot.app (Plot.app (@legal_mk q84 q85 q86 q78) q87) q90 :);
                                                                  have q92 := (@legal_auto _ _ _ (@zoneAll q84 q85 q86 (Chassis.w q83)) (Sheets.den q82) q78 :); have q95 := (fun (q93 : NSA.Obj.El q78.obj) => @Sheets.den_le true q82 (q9
                                                                  (ieval q13 (ieval q79 q93))) :); have q96 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q91 q92) q95 (@plot_proof q78 _ q95) :); have q99 := (fun (q97 : NSA.Obj.El q78.obj) =>
                                                                  @instMulHy._proof_1 ℝ Real.instMul (Slot.t (q4 (ieval q8 (ieval q13 (ieval q79 q97))))) (Slot.ell (q4 (ieval q8 (ieval q13 (ieval q79 q97))))) :);
                                                                  have q100 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q78 :); have q103 := (fun (q101 : NSA.Obj.El q78.obj) => Slot.t._proof_1 (q4
                                                                  (ieval q8 (ieval q13 (ieval q79 q101)))) :); have q104 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q78) q89 :); have q105 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                  Stamp) q100 (Plot.app (Plot.asLegal q5 q78) q104) :); have q106 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.t (q4 (ieval q8 (ieval q13
                                                                  (ieval q79 i))))) q100 (@Transfer.Prog.plot_read _ _ _ _ _ _ q103 q105) :); have q109 := (fun (q107 : NSA.Obj.El q78.obj) => HB.ell._proof_1 (Slot.I (q4 (ieval q8 (ieval q13
                                                                  (ieval q79 q107))))) :); have q112 := (fun (q110 : NSA.Obj.El q78.obj) => Slot.I._proof_1 (q4 (ieval q8 (ieval q13 (ieval q79 q110)))) :);
                                                                  have q113 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _ (fun i => Slot.I (q4 (ieval q8 (ieval q13 (ieval q79 i))))) q100
                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q112 q105) :); have q114 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.ell (q4 (ieval q8 (ieval q13
                                                                  (ieval q79 i))))) q106 (@Transfer.Prog.plot_read _ _ _ _ _ _ q109 q113) :); have q115 := (@Plot.app _ _ _ _ _ _ _ _ (@Sheets.legal_v true q82 q78) (fun i => Slot.mu (q4
                                                                  (ieval q8 (ieval q13 (ieval q79 i))))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q99 q114) :); have q116 := (Plot.app (Plot.app (@legal_mk q84 q85 q86 q78) q87) q115 :);
                                                                  have q119 := (fun (q117 : NSA.Obj.El q78.obj) => @Sheets.den_le true q82 (Slot.mu (q4 (ieval q8 (ieval q13 (ieval q79 q117))))) :); have q120 := (@Plot.app _ _ _ _ _ _ _ _
                                                                  (Plot.app q116 q92) q119 (@plot_proof q78 _ q119) :); have q121 := (Plot.app (Plot.app (@Sub.legal_toHom q84 q85 q86 q78) q96) q120 :); have q122 := (Plot.app
                                                                  (@legal_ribbon _ qi1 qi2 q78) (Plot.app (Plot.asLegal q5 q78) q104) :); have q123 := (Plot.app q122 (Plot.app (Plot.asLegal q11 q78) q89) :);
                                                                  have q124 := (@Plot.app _ _ _ _ _ _ _ _ q123 (fun i => Slot.mu (q4 (ieval q8 (ieval q13 (ieval q79 i))))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q99 q114) :);
                                                                  have q125 := (Plot.app q124 (Plot.app (Plot.asLegal q17 q78) q88) :); have q128 := (fun (q126 : NSA.Obj.El q78.obj) => @ribbon_graph _ qi1 qi2 _ _ _ qi3 (And.left (q80 q126))
                                                                  (And.left (@And.right _ _ (q80 q126))) (And.right (@And.right _ _ (q80 q126))) qi4 :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q121 q125) q128 (@plot_proof q78 _ q128) :) :);
                                                                  have q138 := (@plot_fun q12 (fun i => Lamp z (q4 (ieval q8 (ieval q13 i))) ∧ Params.Strip (cfg z) (q9 (ieval q13 i)) ∧ Playhouse.Handy q15 (q14 i)) (fun i x => Hom (V z (q9
                                                                  (ieval q13 i))) (V z (Slot.mu (q4 (ieval q8 (ieval q13 i)))))) (trivialSpace Unit) q131 (fun i => instLawTrivialSpaceUnit (Lamp z (q4 (ieval q8 (ieval q13 i))) ∧ Params.Strip
                                                                  (cfg z) (q9 (ieval q13 i)) ∧ Playhouse.Handy q15 (q14 i))) (fun i x => Hom.instLawZoneSpace) (fun i h => Sub.toHom (ribbon z (q4 (ieval q8 (ieval q13 i))) (q9 (ieval q13 i))
                                                                  (Slot.mu (q4 (ieval q8 (ieval q13 i)))) (q14 i)) (q137 (q4 (ieval q8 (ieval q13 i))) (q9 (ieval q13 i)) (q14 i) h)) q130 :); have q178 := (fun (q139 : Probe)
                                                                  (q140 : NSA.Obj.El (Arr q139.obj q12.obj)) (q141 : ∀ (j : NSA.Obj.El q139.obj), ¬(Lamp z (q4 (ieval q8 (ieval q13 (ieval q140 j)))) ∧ Params.Strip (cfg z) (q9 (ieval q13
                                                                  (ieval q140 j))) ∧ Playhouse.Handy q15 (q14 (ieval q140 j)))) (q142 : Plot q141) => have q143 := (@legal_auto _ _ _ (@instAllLegalSubtype _ _ _ (@NSA.instAllLegalEl _) _)
                                                                  (Chassis.w q83) q139 :); have q144 := (Plot.app (@legal_ieval_const q139.obj q12.obj q140 q139) (plot_id q139) :); have q145 := (Plot.app
                                                                  (@legal_ieval_const q12.obj q7.obj q13 q139) q144 :); have q146 := (Plot.app (@Sheets.legal_v true q82 q139) (Plot.app (Plot.asLegal q11 q139) q145) :);
                                                                  have q147 := (Plot.app (Plot.app (@legal_mk q84 q85 q86 q139) q143) q146 :); have q148 := (@legal_auto _ _ _ (@zoneAll q84 q85 q86 (Chassis.w q83)) (Sheets.den q82) q139 :);
                                                                  have q151 := (fun (q149 : NSA.Obj.El q139.obj) => @Sheets.den_le true q82 (q9 (ieval q13 (ieval q140 q149))) :); have q152 := (@Plot.app _ _ _ _ _ _ _ _
                                                                  (Plot.app q147 q148) q151 (@plot_proof q139 _ q151) :); have q155 := (fun (q153 : NSA.Obj.El q139.obj) => @instMulHy._proof_1 ℝ Real.instMul (Slot.t (q4 (ieval q8 (ieval q13
                                                                  (ieval q140 q153))))) (Slot.ell (q4 (ieval q8 (ieval q13 (ieval q140 q153))))) :); have q156 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                                  (Option Unit))) Transfer.Prog.empty q139 :); have q159 := (fun (q157 : NSA.Obj.El q139.obj) => Slot.t._proof_1 (q4 (ieval q8 (ieval q13 (ieval q140 q157)))) :);
                                                                  have q160 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q139) q145 :); have q161 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q156 (Plot.app
                                                                  (Plot.asLegal q5 q139) q160) :); have q162 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.t (q4 (ieval q8 (ieval q13 (ieval q140 i))))) q156
                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q159 q161) :); have q165 := (fun (q163 : NSA.Obj.El q139.obj) => HB.ell._proof_1 (Slot.I (q4 (ieval q8 (ieval q13
                                                                  (ieval q140 q163))))) :); have q168 := (fun (q166 : NSA.Obj.El q139.obj) => Slot.I._proof_1 (q4 (ieval q8 (ieval q13 (ieval q140 q166)))) :);
                                                                  have q169 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _ (fun i => Slot.I (q4 (ieval q8 (ieval q13 (ieval q140 i))))) q156
                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q168 q161) :); have q170 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.ell (q4 (ieval q8 (ieval q13
                                                                  (ieval q140 i))))) q162 (@Transfer.Prog.plot_read _ _ _ _ _ _ q165 q169) :); have q171 := (@Plot.app _ _ _ _ _ _ _ _ (@Sheets.legal_v true q82 q139) (fun i => Slot.mu (q4
                                                                  (ieval q8 (ieval q13 (ieval q140 i))))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q155 q170) :); have q172 := (Plot.app (Plot.app (@legal_mk q84 q85 q86 q139) q143) q171 :);
                                                                  have q175 := (fun (q173 : NSA.Obj.El q139.obj) => @Sheets.den_le true q82 (Slot.mu (q4 (ieval q8 (ieval q13 (ieval q140 q173))))) :); have q176 := (@Plot.app _ _ _ _ _ _ _ _
                                                                  (Plot.app q172 q148) q175 (@plot_proof q139 _ q175) :); (Plot.app (Plot.app (@Hom.legal_zero q84 q85 q86 q139) q152) q176 :) :); have q179 := (@plot_fun q12 (fun i =>
                                                                  ¬(Lamp z (q4 (ieval q8 (ieval q13 i))) ∧ Params.Strip (cfg z) (q9 (ieval q13 i)) ∧ Playhouse.Handy q15 (q14 i))) (fun i x => Hom (V z (q9 (ieval q13 i))) (X z (q4 (ieval q8
                                                                  (ieval q13 i))))) (trivialSpace Unit) q131 (fun i => instLawTrivialSpaceUnit ¬(Lamp z (q4 (ieval q8 (ieval q13 i))) ∧ Params.Strip (cfg z) (q9
                                                                  (ieval q13 i)) ∧ Playhouse.Handy q15 (q14 i))) (fun i x => Hom.instLawZoneSpace) (fun i h => 0) q178 :); (@plot_dite _ _ _ _ _ (fun (i : NSA.Obj.El q12.obj) =>
                                                                  @instDecidableAnd (Lamp z (q4 (ieval q8 (ieval q13 i)))) (Params.Strip (cfg z) (q9 (ieval q13 i)) ∧ Playhouse.Handy q15 (q14 i)) (Classical.propDecidable (Lamp z (q4
                                                                  (ieval q8 (ieval q13 i))))) (@instDecidableAnd (Params.Strip (cfg z) (q9 (ieval q13 i))) (Playhouse.Handy q15 (q14 i)) (Classical.propDecidable (Params.Strip (cfg z) (q9
                                                                  (ieval q13 i)))) (Classical.propDecidable (Playhouse.Handy q15 (q14 i))))) _ _ (Plot.app q49 q77) q138 q179 :) :); (@plot_fun q7 (fun i => NSA.Obj.El q16) (fun i x => Hom
                                                                  (V z (q9 i)) (X z (q4 (ieval q8 i)))) q6 q131 (fun i => instLawElInternalSpaceDyn q16) (fun i x => Hom.instLawZoneSpace) (fun (i : NSA.Obj.El q7.obj) => fun
                                                                  (A : NSA.Obj.El q16) => @dite (Hom (V z (q9 i)) (X z (q4 (ieval q8 i)))) (Lamp z (q4 (ieval q8 i)) ∧ Params.Strip (cfg z) (q9 i) ∧ Playhouse.Handy q15 A) (@instDecidableAnd
                                                                  (Lamp z (q4 (ieval q8 i))) (Params.Strip (cfg z) (q9 i) ∧ Playhouse.Handy q15 A) (Classical.propDecidable (Lamp z (q4 (ieval q8 i)))) (@instDecidableAnd (Params.Strip (cfg z)
                                                                  (q9 i)) (Playhouse.Handy q15 A) (Classical.propDecidable (Params.Strip (cfg z) (q9 i))) (Classical.propDecidable (Playhouse.Handy q15 A)))) (fun h => Sub.toHom (ribbon z (q4
                                                                  (ieval q8 i)) (q9 i) (Slot.mu (q4 (ieval q8 i))) A) (q137 (q4 (ieval q8 i)) (q9 i) A h)) (fun h => 0)) q181 :) :); (@plot_fun q2 (fun i => NSA.Obj.El q10) (fun i x =>
                                                                  NSA.Obj.El q16 → Hom (V z x) (X z (q4 i))) q6 q184 (fun i => instLawElInternalSpaceDyn q10) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q2.obj) => fun
                                                                  (x : NSA.Obj.El q10) => fun (A : NSA.Obj.El q16) => @dite (Hom (V z x) (X z (q4 i))) (Lamp z (q4 i) ∧ Params.Strip (cfg z) x ∧ Playhouse.Handy q15 A) (@instDecidableAnd
                                                                  (Lamp z (q4 i)) (Params.Strip (cfg z) x ∧ Playhouse.Handy q15 A) (Classical.propDecidable (Lamp z (q4 i))) (@instDecidableAnd (Params.Strip (cfg z) x) (Playhouse.Handy q15 A)
                                                                  (Classical.propDecidable (Params.Strip (cfg z) x)) (Classical.propDecidable (Playhouse.Handy q15 A)))) (fun h => Sub.toHom (ribbon z (q4 i) x (Slot.mu (q4 i)) A) (q137
                                                                  (q4 i) x A h)) (fun h => 0)) q183 :) :); (@plot_fun q1 (fun i => Slot) (fun i x => (x_1 : NSA.Obj.El q10) → NSA.Obj.El q16 → Hom (V z x_1) (X z x)) q6 (Space.hom q6 q184)
                                                                                                              (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q1.obj) => fun (s : Slot) =>
                                                                                                              fun (x : NSA.Obj.El q10) => fun (A : NSA.Obj.El q16) => @dite (Hom (V z x) (X z s)) (Lamp z s ∧ Params.Strip
                                                                                                              (cfg z) x ∧ Playhouse.Handy q15 A) (@instDecidableAnd (Lamp z s) (Params.Strip (cfg z) x ∧ Playhouse.Handy q15 A)
                                                                                                              (Classical.propDecidable (Lamp z s)) (@instDecidableAnd (Params.Strip (cfg z) x) (Playhouse.Handy q15 A) (Classical.propDecidable
                                                                                                              (Params.Strip (cfg z) x)) (Classical.propDecidable (Playhouse.Handy q15 A)))) (fun h => Sub.toHom (ribbon z s x (Slot.mu s) A)
                                                                                                              (q137 s x A h)) (fun h => 0)) q186 :))

lemma cast_graph (hs : z.Lamp s) (hx : z.cfg.Strip x) (ha : z.Handy A) :
    (z.castLine s x A).graph = z.ribbon s x s.mu A := by
  rw [castLine,dif_pos ⟨hs,hx,ha⟩,Sub.graph_toHom]

lemma cast_zone (hs : z.Lamp s) (hx : z.cfg.Strip x) (ha : z.Handy A) :
    (z.castLine s x A).graph.zone = z.pairzone s x s.mu A := by
  rw [z.cast_graph hs hx ha,z.ribbon_zone hs hx hs.mu ha]

lemma cast_mark (hs : z.Lamp s) (hx : z.cfg.Strip x) (ha : z.Handy A)
    (p : (z.V x).El ⊤) :
    ∀ᶠ b : z.Bench in atTop,
      b.mark s (z.castLine s x A p) = b.tint s A (b.mark s p) := by
  apply z.ribbon_play hs hx hs.mu ha
  rw [←z.cast_graph hs hx ha]
  exact Hom.pair_mem_graph.mpr rfl

/-- Evaluation of sections. -/
abbrev ev (s : Slot) (x : ℝˢ) : z.V x ⟶ₕ z.X s := z.castLine s x 1
/-- Branch action. -/
abbrev br (s : Slot) (A : z.Col) : z.X s ⟶ₕ z.X s := z.castLine s s.mu A
/-- Restriction of slots. -/
abbrev res (s t : Slot) : z.X s ⟶ₕ z.X t := z.ev t s.mu

lemma legal_ev : Legal z.ev := by unfold ev; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (legal_castLine z J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1)
                                    (plot_id J_1)))) a_1) (legal_auto 1 J_1)
lemma legal_br : Legal z.br := by unfold br; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (legal_castLine z J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1)
                                    (plot_id J_1)))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                                    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t)
                                    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) (Transfer.Prog.plot_read
                                    ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp)
                                    (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1)
                                    (plot_id J_1)))))))))) a_1
lemma legal_res : Legal z.res := by unfold res; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (legal_ev z J_1) a_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ =>
  ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ)
  (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))))))

lemma ev_mark (hs : z.Lamp s) (hx : z.cfg.Strip x) (p : (z.V x).El ⊤) :
    ∀ᶠ b : z.Bench in atTop, b.mark s (z.ev s x p) = b.mark s p :=
  (z.cast_mark hs hx z.handy_one p).mono (fun b h => h.trans (b.tint_one ..))

lemma br_mark (hs : z.Lamp s) (ha : z.Handy A) (p : (z.X s).El ⊤) :
    ∀ᶠ b : z.Bench in atTop, b.mark s (z.br s A p) = b.tint s A (b.mark s p) :=
  z.cast_mark hs hs.mu ha p

lemma res_mark (hs : z.Lamp s) (le : t ≤ s) (p : (z.X s).El ⊤) :
    ∀ᶠ b : z.Bench in atTop, b.mark t (z.res s t p) = b.mark t p :=
  z.ev_mark (hs.mono le) hs.mu p

lemma ev_self (hs : z.Lamp s) : z.ev s s.mu = Hom.id _ := by
  ext p
  rw [Hom.id_apply]
  exact z.marked_ext hs (z.ev_mark hs hs.mu p)
