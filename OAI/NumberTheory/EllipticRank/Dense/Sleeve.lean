-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.HX.Fares
public import OAI.NumberTheory.EllipticRank.Dense.Rig

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
set_option synthInstance.maxSize 4096

namespace Params
variable (z : Params)

/-- Padding the slot to standard port width. -/
def cuff (c : Quote) := (z.ports:ℝˢ) - c.s.mu

end Params

namespace Plates
variable (z : Plates true) [z.G.Small Quota]

/-- Source of the specialization probe, including padding. -/
abbrev Load (c : Quote) :=
  ((z.V c.x).pow Quota ×ₕ z.V c.y) ×ₕ z.V (z.cuff c)

abbrev closeUp (c : Quote) := z.linkUp c.s.mu (z.cuff c) z.ports
abbrev issueCols (c : Quote) (f : z.Cart) := z.emitCols c.s c.x c.y f

lemma legal_load : Legal z.Load := by unfold Load; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_prod J) (Plot.app (Plot.app (legal_prod J) (Plot.app (Plot.app (Plot.app (legal_pow J) (Plot.app
                                        (Sheets.legal_V z.toSheets J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × QuoteData) (fun ρ => ℝ) (fun ρ => ρ.2.x) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => QuoteData)
                                        (legal_auto Transfer.Prog.empty J) a)))) (legal_auto Quota J)) (plot_proof fun i => ‹Scale.Small z.G Quota›))) (Plot.app (Sheets.legal_V z.toSheets J) (Transfer.Prog.plot_read
                                        ((_ : PUnit.{1}) × QuoteData) (fun ρ => ℝ) (fun ρ => ρ.2.y) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => QuoteData) (legal_auto Transfer.Prog.empty J) a))))) (Plot.app (Sheets.legal_V z.toSheets J)
  (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ)
  (fixed ℝ) Transfer.Prog.empty ↑(Params.ports z.toParams)) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
  (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × QuoteData) (fun ρ => Stamp) (fun ρ => ρ.2.s) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => QuoteData) (legal_auto Transfer.Prog.empty J) a)))))
  (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ =>
  Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × QuoteData) (fun ρ => Stamp) (fun ρ => ρ.2.s)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => QuoteData) (legal_auto Transfer.Prog.empty J) a)))))))))))

end Plates

namespace Marquee
variable {z : Plates true} {s t : Slot} {x y : ℝˢ} {m : Marquee z} {U : (z.V 1).Sub}
variable [Pages z] [z.G.Small Quota]
variable (m)

/-- Specialization residual + identity on padding, packed into a standard array of unit
sections. -/
def tube (c : Quote) (f : z.Cart) : z.Load c ⟶ₕ (z.V 1).pow z.Ports :=
  m.unsay.comp ((z.closeUp c).comp ((z.issueCols c f).prod (Hom.id _)))

set_option maxRecDepth 100000 in
lemma legal_tube : Legal m.tube := by unfold tube; (set_option backward.isDefEq.respectTransparency false in
                                                             rename_i qi1 qi2
                                                             let q9 := z.toSheets
                                                             let q10 := q9.toParams
                                                             let q11 := Params.Cart q10
                                                             let q13 := q10.G
                                                             let q14 := Chassis.sigX q9.toChassis
                                                             let q15 := Chassis.C q9.toChassis
                                                             let q18 : (Hy ℝ) := hnatCast (Params.ports q10)
                                                             have q21 := Params.instSmallGPorts q10
                                                             let q22 := pow (Sheets.V q9 1) (HFin (Params.ports q10))
                                                             have q24 := @Pages.toSectionPage _ _ qi1
                                                             have q50 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℝ)))
                                                             let q75 := q15.zoneSpace
                                                             exact fun (q1 : Probe) => have q96 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Quote) (q5 : Plot q4) =>
                                                               have q94 : (∀ (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : NSA.Obj.El q6.obj → NSA.Obj.El q11), Plot q8 → Plot fun i => Hom.comp (unsay m) (Hom.comp (Plates.linkUp z
                                                                 ((fun i => Slot.mu (Quote.s (q4 (ieval q7 i)))) i) ((fun i => Params.cuff q10 (q4 (ieval q7 i))) i) q18) (Hom.prod (Plates.emitCols z ((fun i => Quote.s (q4 (ieval q7 i))) i)
                                                                 (Quote.x (q4 (ieval q7 i))) (Quote.y (q4 (ieval q7 i))) (ieval (q8 i))) (Hom.id (Sheets.V q9 ((fun i => Params.cuff q10 (q4 (ieval q7 i))) i)))))) := (fun (q6 : Probe)
                                                               (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : NSA.Obj.El q6.obj → NSA.Obj.El q11) (q12 : Plot q8) => have q16 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q6)
                                                               (plot_id q6) :); have q17 := (Plot.app (@Plates.legal_load _ qi2 q6) (Plot.app (Plot.asLegal q5 q6) q16) :); have q19 := (@legal_auto _ _ _ (@Obj.instAllLegal q13 q14 q15)
                                                               (Sheets.V q9 q18) q6 :); have q20 := (Plot.app (Plot.app (@Hom.legal_comp q13 q14 q15 q6) q17) q19 :); have q23 := (@legal_auto _ _ _ (@Obj.instAllLegal q13 q14 q15) q22 q6 :);
                                                               have q25 := (@legal_auto _ _ _ (@Hom.instAllLegal q13 q14 q15 _ _) (unsay m) q6 :); have q28 := (fun (q26 : NSA.Obj.El q6.obj) => @instMulHy._proof_1 ℝ Real.instMul (Slot.t
                                                               (Quote.s (q4 (ieval q7 q26)))) (Slot.ell (Quote.s (q4 (ieval q7 q26)))) :); have q29 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q6 :);
                                                               have q31 := (fun (q30 : NSA.Obj.El q6.obj) => Slot.t._proof_1 (Quote.s (q4 (ieval q7 q30))) :); have q33 := (fun (q32 : NSA.Obj.El q6.obj) => Quote.s._proof_1 (q4
                                                               (ieval q7 q32)) :); have q34 := (Transfer.Prog.plot_push _ (fun ρ => QuoteData) q29 (Plot.app (Plot.asLegal q5 q6) q16) :); let q35 := (fun i => Quote.s (q4 (ieval q7 i)) :);
                                                               have q36 := (@Transfer.Prog.plot_push _ _ (fun ρ => Stamp) _ _ q35 q29 (@Transfer.Prog.plot_read _ _ _ _ _ _ q33 q34) :); have q37 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                               ℝ) _ _ (fun i => Slot.t (Quote.s (q4 (ieval q7 i)))) q29 (@Transfer.Prog.plot_read _ _ _ _ _ _ q31 q36) :); have q40 := (fun (q38 : NSA.Obj.El q6.obj) => HB.ell._proof_1 (Slot.I
                                                               (Quote.s (q4 (ieval q7 q38)))) :); have q42 := (fun (q41 : NSA.Obj.El q6.obj) => Slot.I._proof_1 (Quote.s (q4 (ieval q7 q41))) :); have q43 := (@Transfer.Prog.plot_push _ _
                                                               (fun ρ => Band) _ _ (fun i => Slot.I (Quote.s (q4 (ieval q7 i)))) q29 (@Transfer.Prog.plot_read _ _ _ _ _ _ q42 q36) :); have q44 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                               ℝ) _ _ (fun i => Slot.ell (Quote.s (q4 (ieval q7 i)))) q37 (@Transfer.Prog.plot_read _ _ _ _ _ _ q40 q43) :); let q45 := (fun i => Slot.mu (Quote.s (q4 (ieval q7 i))) :);
                                                               have q46 := (@Plot.app _ _ _ _ _ _ _ _ (@Sheets.legal_V true q9 q6) q45 (@Transfer.Prog.plot_read _ _ _ _ _ _ q28 q44) :); have q49 := (fun (q47 : NSA.Obj.El q6.obj) =>
                                                               @instSubHy._proof_1 ℝ Real.instSub q18 (Slot.mu (Quote.s (q4 (ieval q7 q47)))) :); have q51 := (@legal_auto _ _ _ q50 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ)
                                                               (fixed ℝ) Transfer.Prog.empty q18) q6 :); have q52 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ q45 q51 (@Transfer.Prog.plot_read _ _ _ _ _ _ q28 q44) :);
                                                               let q53 := (fun i => Params.cuff q10 (q4 (ieval q7 i)) :); have q54 := (@Plot.app _ _ _ _ _ _ _ _ (@Sheets.legal_V true q9 q6) q53
                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q49 q52) :); have q55 := (Plot.app (Plot.app (@legal_prod q13 q14 q15 q6) q46) q54 :); have q56 := (Plot.app (Plot.app
                                                               (@Hom.legal_comp q13 q14 q15 q6) q17) q55 :); have q57 := (@Plot.app _ _ _ _ _ _ _ _ (@Plates.legal_linkUp true z q6) q45 (@Transfer.Prog.plot_read _ _ _ _ _ _ q28 q44) :);
                                                               have q58 := (@Plot.app _ _ _ _ _ _ _ _ q57 q53 (@Transfer.Prog.plot_read _ _ _ _ _ _ q49 q52) :); have q59 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) q18 q6 :);
                                                               have q60 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Quota q6 :); have q62 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_pi q13 q14 q15 q6) q60) (fun
                                                               (q61 : NSA.Obj.El q6.obj) => qi2) (@plot_proof q6 _ (fun (q61 : NSA.Obj.El q6.obj) => qi2)) :); have q74 := (fun (q63 : Probe) (q64 : NSA.Obj.El (Arr q63.obj q6.obj))
                                                               (q65 : NSA.Obj.El q63.obj → NSA.Obj.El Quota) (q66 : Plot q65) => have q68 := (fun (q67 : NSA.Obj.El q63.obj) => Quote.x._proof_1 (q4 (ieval q7 (ieval q64 q67))) :);
                                                               have q69 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q63 :); have q70 := (Plot.app (@legal_ieval_const q63.obj q6.obj q64 q63)
                                                               (plot_id q63) :); have q71 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q63) q70 :); have q72 := (Transfer.Prog.plot_push _ (fun ρ => QuoteData) q69 (Plot.app
                                                               (Plot.asLegal q5 q63) q71) :); (@Plot.app _ _ _ _ _ _ _ _ (@Sheets.legal_V true q9 q63) (fun i => Quote.x (q4 (ieval q7 (ieval q64 i))))
                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q68 q72) :) :); have q76 := (@plot_fun q6 (fun i => NSA.Obj.El Quota) (fun i x => HX.Obj q15) (internalSpace Dyn)
                                                               (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} q75 q75)) (fun i => instLawElInternalSpaceDyn Quota) (fun i x => instLawProdInternalSpaceDynZoneSpace)
                                                               (fun i x => Sheets.V q9 (Quote.x (q4 (ieval q7 i)))) q74 :); have q77 := (Plot.app (@legal_prod q13 q14 q15 q6) (Plot.app q62 q76) :); have q79 := (fun
                                                               (q78 : NSA.Obj.El q6.obj) => Quote.y._proof_1 (q4 (ieval q7 q78)) :); have q80 := (@Plot.app _ _ _ _ _ _ _ _ (@Sheets.legal_V true q9 q6) (fun i => Quote.y (q4 (ieval q7 i)))
                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q79 q34) :); have q81 := (Plot.app (@Hom.legal_prod q13 q14 q15 q6) (Plot.app q77 q80) :); have q82 := (@Plot.app _ _ _ _ _ _ _ _
                                                               (@Sheets.legal_X true q9 q6) q35 (@Transfer.Prog.plot_read _ _ _ _ _ _ q33 q34) :); have q83 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Plates.legal_emitCols true z q6) q60) (fun
                                                               (q61 : NSA.Obj.El q6.obj) => qi2) (@plot_proof q6 _ (fun (q61 : NSA.Obj.El q6.obj) => qi2)) :); have q84 := (@Plot.app _ _ _ _ _ _ _ _ q83 q35
                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q33 q34) :); have q86 := (fun (q85 : NSA.Obj.El q6.obj) => Quote.x._proof_1 (q4 (ieval q7 q85)) :);
                                                               have q87 := (@Plot.app _ _ _ _ _ _ _ _ q84 (fun i => Quote.x (q4 (ieval q7 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q86 q34) :); have q88 := (@Plot.app _ _ _ _ _ _ _ _ q87
                                                               (fun i => Quote.y (q4 (ieval q7 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q79 q34) :); have q89 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type))
                                                               (Params.branch q10) q6 :); have q90 := (Plot.app (Plot.app (Plot.app (legal_ieval q6) q60) q89) q12 :); have q91 := (Plot.app (Plot.app (Plot.app (Plot.app q81 q82) q54) q54)
                                                               (Plot.app q88 q90) :); have q92 := (Plot.app q91 (Plot.app (@Hom.legal_id q13 q14 q15 q6) q54) :); have q93 := (Plot.app (Plot.app (Plot.app q56 q19) (Plot.app q58 q59)) q92 :);
                                                               (Plot.app (Plot.app (Plot.app q20 q23) q25) q93 :) :); (@plot_fun q2 (fun i => NSA.Obj.El q11) (fun i x => Hom (Plates.Load z (q4 i)) q22) (internalSpace Dyn) q75 (fun i =>
                                                               instLawElInternalSpaceDyn q11) (fun i x => Hom.instLawZoneSpace) (fun i f => Hom.comp (unsay m) (Hom.comp (Plates.closeUp z (q4 i)) (Hom.prod (Plates.issueCols z (q4 i) f)
                                                               (Hom.id (Sheets.V q9 (Params.cuff q10 (q4 i))))))) q94 :) :); (@plot_fun q1 (fun i => Quote) (fun i x => NSA.Obj.El q11 → Hom (Plates.Load z x) q22) (internalSpace Dyn)
                                                                                                                                (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) q75) (fun i => instLawElInternalSpaceDyn (fixed QuoteData))
                                                                                                                                (fun i x => instLawForallHom) (fun i c f => Hom.comp (unsay m) (Hom.comp (Plates.closeUp z c) (Hom.prod
                                                                                                                                (Plates.issueCols z c f) (Hom.id (Sheets.V q9 (Params.cuff q10 c)))))) q96 :))

variable {c : Quote}

omit [Pages z] [z.G.Small Quota] in
include m in
lemma cuff_width (h : z.Client c) : z.Width (z.cuff c) := by
  unfold Params.cuff; (set_option backward.isDefEq.respectTransparency false in
                       let q2 := z.toParams
                       let q3 : (Hy ℝ) := hnatCast (Params.ports q2)
                       let q4 := q3 - Slot.mu (Quote.s c)
                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                       let q7 := Slot.t (Quote.s c)
                       let q8 := q7 * Slot.ell (Quote.s c)
                       let q9 := Tropic.Step.one q6
                       let q10 := HB.ell (Slot.I (Quote.s c))
                       let q11 : (Tropic.Basis q6) := { base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => q8) (Tropic.fork q6 2 (fun h => q3) fun h => q9)) (Tropic.fork q6 5 (Tropic.fork q6 4
                         (fun h => Slot.mu (Quote.s c) + 1) fun h => Tropic.Op.sub q6 (Slot.mu (Quote.s c) + 1) q3) (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 q9 q10) fun h => q10)) }
                       have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 0 q4 17 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q11 2 q3 17 rfl rfl) (Tropic.Op.subRow q6 q3 q8)
                       have q13 := Tropic.spot_intro q6 q11 4 (Slot.mu (Quote.s c) + 1) 17 rfl rfl
                       have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q11 3 q9 17 rfl rfl) _ _ q13 rfl
                       have q15 := Tropic.Lin.rzPlus _ _ _ q12 _ (Tropic.Lin.rzNeg _ _ _ q14)
                       have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 5 _ 17 rfl rfl) q3 _ (Tropic.spot_intro q6 q11 2 q3 17 rfl rfl) _ _ q13 (@Tropic.Op.subRow q6 _ q3)) _
                         (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 6 _ 17 rfl rfl) q10 _ (@Tropic.spot_intro q6 q11 7 q10 17 rfl rfl) q9 _ (Tropic.spot_intro q6 q11 3 q9 17 rfl rfl)
                         (@Tropic.Op.subRow q6 q9 q10)))
                       have q17 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
                       let q21 := Tropic.Step.two q6
                       let q25 := Tropic.Step.zero q6
                       have q27 := fun (q24 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 q25 q7) (Slot.t_pos (Quote.s c)) (Tropic.Step.of_zero q6 q7 true q24)
                       have q30 := fun (q28 : Tropic.Good q6 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q6 true true q10) (Tropic.Op.ltNot q6 q25 q10) (HB.ell_pos (Slot.I (Quote.s c))) (Tropic.Step.of_zero q6 q10 true q28)
                       have q35 := Params.Extra.ports (Params.Live.offstage (Params.Client.live h))
                       have q36 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.mu (Quote.s c) + 1) q3)) (Tropic.Op.leSub q6 (Slot.mu (Quote.s c) + 1) q3) q35
                       have q37 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q6 q11 5 _ 17 rfl rfl) q36
                       have q40 := fun (q38 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q9 q10)) => @Iff.mp (q10 < 1) _ (Tropic.Op.ltNot q6 q10 q9) (Slot.ell_lt (Quote.s c)) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q9 q10)
                         (@Tropic.Step.sign_cover q6 _ q38))
                       have q41 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q6 q11 6 _ 17 rfl rfl) (Classical.byContradiction q40)
                       have q42 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q37 (Tropic.Pack.spot (Nat.pow 17 6)) q41
                       have q46 := fun (q34 : ¬Tropic.Promo q6 true q10 q4) => have q43 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q11 0 q4 17 rfl rfl) q34 :); have q44 := (Tropic.Lin.plus _ _ _ _ _ q17 (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 17 0))) q43 :); (Tropic.Lin.finish q6 q11 true q10 true (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.spot_intro q6 q11 7 q10 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 17 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 2)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot
                                                                       (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q42) 0 (@Tropic.checked q6 q11 _ 17 rfl rfl) (@Iff.mp _ _
                         (Tropic.Op.ltNot q6 q25 q10) (HB.ell_pos (Slot.I (Quote.s c)))) :)
                       have q48 := fun (q33 : ¬Tropic.Good q6 true false q4) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q46) (Tropic.Step.sign_cover _ _ q33)
                       let q51 := q2.toSettings
                       have q52 := @Iff.mp _ (¬Tropic.Cmp q6 q21 (Scale.v q51.G) q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                       have q53 := Tropic.Step.cmp_link q6 (Scale.v q51.sharp) (Scale.v q51.G) q9 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q52)
                       have q58 := fun (q56 : ¬Tropic.Good q6 true false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 q25 q7) (Slot.t_pos (Quote.s c)) (Tropic.Step.sign_cover _ _ q56)
                       have q61 := fun (q59 : ¬Tropic.Good q6 true false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q6 true true q10) (Tropic.Op.ltNot q6 q25 q10) (HB.ell_pos (Slot.I (Quote.s c))) (Tropic.Step.sign_cover _ _ q59)
                       have q62 := Tropic.Step.prod_sign q6 q7 q10 q8 rfl false false (Classical.byContradiction q58) (Classical.byContradiction q61)
                       have q63 := Tropic.Lin.ofGood _ _ _ q4 false _ _ (Tropic.spot_intro q6 q11 1 q8 17 rfl rfl) q62
                       have q66 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q46)
                       have q68 := fun (q54 : ¬Tropic.Cmp q6 q21 q4 q3) => have q55 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q11 2 q3 17 rfl rfl) q54 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 17 2))) q55 (Tropic.Pack.spot (Nat.pow 17 1)) q63 :); have q65 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q11 _ q4 _ (@Tropic.Lin.rzNeg q6 q11 _ q12)) _ q64 :);
                         (Tropic.Lin.finish q6 q11 true q4 true (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro q6 q11 0 q4 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.spot
                            (Nat.pow 17 1)))) q65 0 (@Tropic.checked q6 q11 _ 17 rfl rfl) q66 :)
                       have q69 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q46)
                       have q70 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 0 q4 17 rfl rfl) _ _ (Tropic.spot_intro q6 q11 2 q3 17 rfl rfl) (Classical.byContradiction q68) (Tropic.Step.cmp_link _ q21 _ _ q69 q30)
                         (Tropic.Mag.twoMark q6 (Scale.v (Params.d q2)))
                       have q82 := fun (q80 : Tropic.Good q6 true true q8) => Tropic.Step.prod_nz q6 q7 q10 q8 rfl q27 q30 (Tropic.Step.sign_zero _ _ q62 q80)
                       have q99 := fun (q1 : ¬Params.Width q2 q4) => have q50 := (fun (q32 : Tropic.Cmp q6 (Scale.v (Params.d q2)) q4 q9) => have q49 := (@And.intro (0 ≤ q4) (Scale.Mod (Params.d q2) q4)
                         (Classical.byContradiction q48) q32 :); (q1 q49 :) :); have q73 := (fun (q31 : ¬Tropic.Good q6 false false q3) => have q71 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q11 _ _ q3 _
                         (Tropic.spot_intro q6 q11 2 q3 17 rfl rfl) q9 _ (Tropic.spot_intro q6 q11 3 q9 17 rfl rfl) (@And.right _ _ (@stage z m)) q31 (@Tropic.Mag.rootMark q6 _)) _ q70 :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _
                         (Tropic.spot_intro q6 q11 3 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q11 0 q4 17 rfl rfl) q50 q53 _ q71 (@Tropic.checked q6 q11 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :) :); have q75 := (fun
                         (q23 : Tropic.Cmp q6 q21 q8 q3) => Tropic.Step.cmp_link _ _ _ _ q23 (Tropic.Step.prod_nz q6 q7 q10 q8 rfl q27 q30) (Classical.byContradiction q73) :); have q76 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                         (Tropic.spot_intro q6 q11 2 q3 17 rfl rfl) q75 :); have q84 := (fun (q22 : ¬Tropic.Promo q6 false q8 q4) => have q77 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q11 0 q4 17 rfl rfl) q22 :);
                         have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) q76 (Tropic.Pack.spot (Nat.pow 17 0)) q77 :); have q79 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q11 _ q8 _
                         (@Tropic.Lin.rzNeg q6 q11 _ q12)) _ q78 :); (Tropic.Lin.finish q6 q11 true q8 true (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q6 q11 1 q8 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))
                         (Tropic.Pack.spot (Nat.pow 17 0)))) q79 0 (@Tropic.checked q6 q11 _ 17 rfl rfl) q82 :) :); have q85 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q84) :);
                         have q86 := (Tropic.Step.cmp_link _ q21 _ _ q85 (Tropic.Step.prod_nz q6 q7 q10 q8 rfl q27 q30) :); have q88 := (fun (q20 : Tropic.Cmp q6 q21 q4 q3) => Tropic.Step.cmp_link _ _ _ _ q20 q86
                         (Classical.byContradiction q73) :); have q89 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q11 2 q3 17 rfl rfl) q88 :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 17 2))) q89 (Tropic.Pack.spot (Nat.pow 17 1)) q63 :); have q91 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q11 _ q4 _ (@Tropic.Lin.rzNeg q6 q11 _ q12)) _ q90 :); have q93 := (fun
                         (q19 : ¬Tropic.Good q6 true true q4) => Tropic.Lin.finish q6 q11 true q4 true (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro q6 q11 0 q4 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))
                         (Tropic.Pack.spot (Nat.pow 17 1)))) q91 0 (@Tropic.checked q6 q11 _ 17 rfl rfl) q19 :); have q95 := (fun (q18 : Tropic.Promo q6 true q10 q4) => Tropic.Step.promo_sign _ _ _ _ q18 (Classical.byContradiction q93) :);
                         have q96 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q11 0 q4 17 rfl rfl) q95 :); have q97 := (Tropic.Lin.plus _ _ _ _ _ q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q96 :);
                         (Tropic.Lin.finish q6 q11 true q10 true (Tropic.Pack.spot (Nat.pow 17 7)) (@Tropic.spot_intro _ _ 7 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 17 1)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot
                            (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 17 3))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.spot (Nat.pow 17 6))))
                            (Tropic.Lin.plus _ _ _ _ _ q97 _ q42) 0 (@Tropic.checked q6 q11 _ 17 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q25 q10) (HB.ell_pos (Slot.I (Quote.s c)))) :)
                       exact Classical.byContradiction q99)

omit [z.G.Small Quota] in
include m in
lemma close_bij (h : z.Client c) : (z.closeUp c).Bijective :=
  z.bij_linkUp h.live.mu (m.cuff_width h) m.stage (by unfold Params.cuff; (set_option backward.isDefEq.respectTransparency false in
                                                                           let q2 := z.toSettings
                                                                           let q3 := Scale.v q2.sharp
                                                                           let q4 : (Hy ℝ) := hnatCast (Params.ports z.toParams)
                                                                           let q5 := Slot.mu (Quote.s c) + (q4 - Slot.mu (Quote.s c))
                                                                           have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                           let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                           let q8 := q5 - q4
                                                                           have q9 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q4 - Slot.mu (Quote.s c)) fun h => Slot.t (Quote.s c) * Slot.ell
                                                                                                                (Quote.s c)) (Tropic.fork q7 2 (fun h => q4) (Tropic.fork q7 3 (fun h => q5) fun h => q8)) }) 1 (Slot.t (Quote.s c) * Slot.ell
                                                                             (Quote.s c)) 11 rfl rfl
                                                                           have q10 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q4 - Slot.mu (Quote.s c)) fun h => Slot.t (Quote.s c) * Slot.ell
                                                                                                                 (Quote.s c)) (Tropic.fork q7 2 (fun h => q4) (Tropic.fork q7 3 (fun h => q5) fun h => q8)) }) 0 (q4 - Slot.mu
                                                                             (Quote.s c)) 11 rfl rfl
                                                                           have q11 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q4 - Slot.mu (Quote.s c)) fun h => Slot.t (Quote.s c) * Slot.ell
                                                                                                                 (Quote.s c)) (Tropic.fork q7 2 (fun h => q4) (Tropic.fork q7 3 (fun h => q5) fun h => q8)) }) 3 q5 11 rfl rfl
                                                                           have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q5)
                                                                           have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 _ q8 _ (@Tropic.spot_intro q7 _ 4 q8 11 rfl rfl) q4 _ (@Tropic.spot_intro q7 _ 2 q4 11 rfl rfl) q5 _ q11
                                                                             (@Tropic.Op.subRow q7 q5 q4))
                                                                           have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 _ _ _ q10 _ _ q9 q4 _ (@Tropic.spot_intro q7 _ 2 q4 11 rfl rfl) (@Tropic.Op.subRow q7 q4 _))
                                                                           have q15 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
                                                                           let q17 := Tropic.Step.one q7
                                                                           have q19 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.h) (Scale.v q2.G) q17) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                                                           have q20 := Tropic.Step.cmp_link q7 q3 (Scale.v q2.G) q17 (@And.right _ _ (@And.right _ _ (@Settings.on_G q2))) (Tropic.Step.cmp_z _ _ _ _ q19)
                                                                           have q23 := fun (q1 : ¬AlmostEq q3 q5 q4) => have q18 := (fun (q16 : ¬Tropic.Cmp q7 q3 q17 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q16) :);
                                                                             have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q20 :);
                                                                             (Tropic.Lin.finish q7 ({ base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q4 - Slot.mu (Quote.s c)) fun h => Slot.t (Quote.s c) * Slot.ell
                                                                                                        (Quote.s c)) (Tropic.fork q7 2 (fun h => q4) (Tropic.fork q7 3 (fun h => q5) fun h => q8)) }) false q8 true (Tropic.Pack.spot
                                                                                (Nat.pow 11 4)) (@Tropic.spot_intro _ _ 4 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))))
                                                                                (Tropic.Lin.ofZero _ _ false q8 _ q15) 0 (@Tropic.checked q7 _ _ 11 rfl rfl) q21 :)
                                                                           exact Classical.byContradiction q23))

lemma tube_surj (h : z.Client c) (f) : (m.tube c f).Surjective := by
  intro σ v
  have p := h.live.mu.pass (h.wide m.roomy).2.width (by (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 := z.toSettings
                                                         let q3 := Scale.v q2.sharp
                                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                         have q6 := Tropic.Op.subRow q5 (Slot.t (Quote.s c) * Slot.ell (Quote.s c)) (Quote.y c)
                                                         let q7 := max (Slot.mu (Quote.s c) - Quote.y c) 0
                                                         let q8 := Tropic.Op.sub q5 q7 (Slot.mu (Quote.s c) - Quote.y c)
                                                         let q9 := Params.floorWide z.toParams
                                                         let q10 := Tropic.Op.sub q5 q9 (Slot.t (Quote.s c) * Slot.ell (Quote.s c))
                                                         let q11 : (Tropic.Basis q5) := { base := 21, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Slot.mu (Quote.s c) - Quote.y c) fun h => Quote.y c)
                                                                                            (Tropic.fork q5 2 (fun h => Slot.t (Quote.s c) * Slot.ell (Quote.s c)) (Tropic.fork q5 3 (fun h => q8) fun h => q7))) (Tropic.fork q5 6
                                                           (Tropic.fork q5 5 (fun h => Tropic.Op.sub q5 q7 (Tropic.Step.zero q5)) fun h => Tropic.Step.zero q5) (Tropic.fork q5 7 (fun h => q10) (Tropic.fork q5 8 (fun h => q9) fun h =>
                                                           Tropic.Op.sub q5 q9 (Quote.y c)))) }
                                                         have q12 := Tropic.spot_intro q5 q11 0 (Slot.mu (Quote.s c) - Quote.y c) 21 rfl rfl
                                                         have q13 := Tropic.spot_intro q5 q11 1 (Quote.y c) 21 rfl rfl
                                                         have q14 := Tropic.spot_intro q5 q11 2 (Slot.t (Quote.s c) * Slot.ell (Quote.s c)) 21 rfl rfl
                                                         have q15 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 q6)
                                                         have q16 := Tropic.Op.subRow q5 q7 (Slot.mu (Quote.s c) - Quote.y c)
                                                         have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 3 q8 21 rfl rfl) _ _ q12 _ _ (Tropic.spot_intro q5 q11 4 q7 21 rfl rfl) q16
                                                         have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q10 _ (@Tropic.spot_intro q5 q11 7 q10 21 rfl rfl) _ _ q14 q9 _
                                                           (@Tropic.spot_intro q5 q11 8 q9 21 rfl rfl) (@Tropic.Op.subRow q5 q9 _))) _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 9 _ 21 rfl rfl) _ _ q13 q9 _
                                                           (@Tropic.spot_intro q5 q11 8 q9 21 rfl rfl) (@Tropic.Op.subRow q5 q9 _))
                                                         have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 5 _ 21 rfl rfl) _ _
                                                           (@Tropic.spot_intro q5 q11 6 _ 21 rfl rfl) q7 _ (Tropic.spot_intro q5 q11 4 q7 21 rfl rfl) (@Tropic.Op.subRow q5 q7 _))) _ q18
                                                         have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q15 _ q17) _ q19
                                                         have q21 := Tropic.spot_intro q5 q11 6 (Tropic.Step.zero q5) 21 rfl rfl
                                                         have q22 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
                                                         have q23 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q21 (Tropic.Step.of_zero _ _ false q22)
                                                         have q24 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q20) (Tropic.Pack.spot (Nat.pow 21 6)) q23
                                                         have q27 := Tropic.Op.ltNot q5 (Slot.t (Quote.s c) * Slot.ell (Quote.s c)) q9
                                                         have q28 := Tropic.Op.leSub q5 q9 (Slot.t (Quote.s c) * Slot.ell (Quote.s c))
                                                         have q31 := fun (q26 : Tropic.Good q5 false false q10) => have q29 := (@Iff.mpr _ (Tropic.Good q5 true true q10) q28 (Tropic.Step.of_zero _ _ true q26) :);
                                                           (@Iff.mp (Slot.mu (Quote.s c) < q9) _ q27 (Params.Live.lt (Params.Client.live h)) q29 :)
                                                         have q33 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 5 _ 21 rfl rfl) _ _ q21 q7 _
                                                           (Tropic.spot_intro q5 q11 4 q7 21 rfl rfl) (@Tropic.Op.subRow q5 q7 _)))
                                                         let q38 := Tropic.Step.one q5
                                                         let q40 := q2.bar
                                                         have q41 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q40 q38) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                         have q42 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q40 q38 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q41)
                                                         have q49 := And.right (@And.right _ _ (@Params.Client.wide _ c h (@roomy z m)))
                                                         have q50 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q9 (Quote.y c))) (Tropic.Op.leSub q5 q9 (Quote.y c)) q49
                                                         have q51 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q5 q11 9 _ 21 rfl rfl) q50
                                                         have q52 := Tropic.Op.maxY q5 (Slot.mu (Quote.s c) - Quote.y c) (Tropic.Step.zero q5)
                                                         have q53 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q5 q11 5 _ 21 rfl rfl) q52
                                                         have q54 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 5)) q53 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q51
                                                         have q58 := fun (q56 : Tropic.Good q5 true true q10) => @Iff.mp (Slot.mu (Quote.s c) < q9) _ q27 (Params.Live.lt (Params.Client.live h)) (@Iff.mpr _ _ q28 q56)
                                                         have q60 := fun (q1 : ¬AlmostLE q3 (Slot.mu (Quote.s c)) (Quote.y c)) => have q39 := (fun (q37 : ¬Tropic.Cmp q5 q3 q38 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q37) :);
                                                           have q43 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q42 :); have q45 := (fun (q32 : ¬Tropic.Good q5 false false q8) => have q34 := (Tropic.Op.maxComp q5
                                                           (Slot.mu (Quote.s c) - Quote.y c) (Tropic.Step.zero q5) q32 :); have q35 := (Tropic.Lin.ofGood _ _ false q7 false _ _ (@Tropic.spot_intro q5 q11 5 _ 21 rfl rfl) q34 :);
                                                           have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Lin.ofGood _ _ false q7 false _ _ q21 rfl) (Tropic.Pack.spot (Nat.pow 21 5)) q35 :);
                                                           (Tropic.Lin.finish q5 q11 false q7 false (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.spot_intro q5 q11 4 q7 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                           (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q36) 0 (@Tropic.checked q5 q11 _ 21 rfl rfl) q43 :) :); have q47 := (fun (q25 : Tropic.Cmp q5
                                                           (Tropic.Step.two q5) q10 q8) => Tropic.Step.cmp_link _ _ _ _ q25 q31 (Classical.byContradiction q45) :); have q48 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                           (Tropic.spot_intro q5 q11 3 q8 21 rfl rfl) q47 :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q48 _ q54 :);
                                                           (Tropic.Lin.finish q5 q11 true q10 true (Tropic.Pack.spot (Nat.pow 21 7)) (@Tropic.spot_intro _ _ 7 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))
                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 21 8))))))) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q55) 0 (@Tropic.checked q5 q11 _ 21 rfl rfl) q58 :)
                                                         exact Classical.byContradiction q60))
  obtain ⟨a,e⟩ := (m.close_bij h).2 (z.parcel _ v)
  refine ⟨El.pair (El.pair 0 (z.vx _ _ 1 a.fst)) a.snd,?_⟩
  rw [tube,Hom.comp_apply,Hom.comp_apply]
  simp only [Hom.prod_apply, Plates.issueCols, Plates.emitCols, Hom.copair_apply,El.fst_pair,
    El.snd_pair, Hom.apply_zero, zero_add, Hom.id_apply]
  rw [← Hom.comp_apply (g := z.ev ..),z.ev_vx h.live p,z.ev_self h.live,z.ver_one h.live,
    Hom.comp_id, Hom.id_apply,El.eta,e,unsay,Hom.inv_apply]

omit [z.G.Small Quota] in
lemma packed : m.unsay.preimage (U.pow z.Ports) = m.reach U z.ports := by
  rw [← m.parcel_image U m.stage]
  ext a; rw [Hom.mem_preimage,Hom.mem_image]; constructor
  · intro h; exact ⟨_,h,Hom.apply_inv ..⟩
  · rintro ⟨b,h,rfl⟩; rwa [unsay,Hom.inv_apply]

omit [z.G.Small Quota] in
lemma reach_ht (level : z.height U.zone = 0) (x) :
    z.height (m.reach U x).zone = 0 :=
  z.Q.ht_isWeight.sup_zero
    (z.Q.ht_isWeight.inf_zero (m.height_spread U level) (z.ht_v x)) z.ht_den

variable {m}
/-- Preimage under probe = mask × cuff cut. -/
lemma pocket (h : z.Client c) (full : m.Full U) (f) :
    (m.tube c f).preimage (U.pow z.Ports) =
      (z.maskCols c.s c.x c.y f (m.reach U c.s.mu)).prod (m.reach U (z.cuff c)) := by
  have e := full.splice h.live.mu (m.cuff_width h) m.stage (by unfold Params.cuff; (set_option backward.isDefEq.respectTransparency false in
                                                                                    let q2 := z.toSettings
                                                                                    let q3 := Scale.v q2.sharp
                                                                                    let q4 : (Hy ℝ) := hnatCast (Params.ports z.toParams)
                                                                                    let q5 := Slot.mu (Quote.s c) + (q4 - Slot.mu (Quote.s c))
                                                                                    have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                    let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                                    let q8 := q5 - q4
                                                                                    have q9 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q4 - Slot.mu (Quote.s c)) fun h => Slot.t
                                                                                                                         (Quote.s c) * Slot.ell (Quote.s c)) (Tropic.fork q7 2 (fun h => q4) (Tropic.fork q7 3 (fun h => q5) fun h => q8)) }) 1
                                                                                      (Slot.t (Quote.s c) * Slot.ell (Quote.s c)) 11 rfl rfl
                                                                                    have q10 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q4 - Slot.mu (Quote.s c)) fun h => Slot.t
                                                                                                                          (Quote.s c) * Slot.ell (Quote.s c)) (Tropic.fork q7 2 (fun h => q4) (Tropic.fork q7 3 (fun h => q5) fun h => q8)) }) 0
                                                                                      (q4 - Slot.mu (Quote.s c)) 11 rfl rfl
                                                                                    have q11 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q4 - Slot.mu (Quote.s c)) fun h => Slot.t
                                                                                                                          (Quote.s c) * Slot.ell (Quote.s c)) (Tropic.fork q7 2 (fun h => q4) (Tropic.fork q7 3 (fun h => q5) fun h =>
                                                                                      q8)) }) 3 q5 11 rfl rfl
                                                                                    have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q5)
                                                                                    have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 _ q8 _ (@Tropic.spot_intro q7 _ 4 q8 11 rfl rfl) q4 _
                                                                                      (@Tropic.spot_intro q7 _ 2 q4 11 rfl rfl) q5 _ q11 (@Tropic.Op.subRow q7 q5 q4))
                                                                                    have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 _ _ _ q10 _ _ q9 q4 _ (@Tropic.spot_intro q7 _ 2 q4 11 rfl rfl) (@Tropic.Op.subRow q7 q4 _))
                                                                                    have q15 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
                                                                                    let q17 := Tropic.Step.one q7
                                                                                    have q19 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.h) (Scale.v q2.G) q17) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                                                                    have q20 := Tropic.Step.cmp_link q7 q3 (Scale.v q2.G) q17 (@And.right _ _ (@And.right _ _ (@Settings.on_G q2))) (Tropic.Step.cmp_z _ _ _ _ q19)
                                                                                    have q23 := fun (q1 : ¬AlmostEq q3 q5 q4) => have q18 := (fun (q16 : ¬Tropic.Cmp q7 q3 q17 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q16) :);
                                                                                      have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q20 :);
                                                                                      (Tropic.Lin.finish q7 ({ base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q4 - Slot.mu (Quote.s c)) fun h => Slot.t (Quote.s c) * Slot.ell
                                                                                                                 (Quote.s c)) (Tropic.fork q7 2 (fun h => q4) (Tropic.fork q7 3 (fun h => q5) fun h => q8)) }) false q8 true (Tropic.Pack.spot
                                                                                         (Nat.pow 11 4)) (@Tropic.spot_intro _ _ 4 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                         (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))
                                                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                                                                                         (Tropic.Pack.spot (Nat.pow 11 3))))))) (Tropic.Lin.ofZero _ _ false q8 _ q15) 0 (@Tropic.checked q7 _ _ 11 rfl rfl) q21 :)
                                                                                    exact Classical.byContradiction q23))
  rw [tube,Hom.preimage_comp,m.packed,Hom.preimage_comp,← e,
    (m.close_bij h).1.preimage_image]
  ext; simp [Plates.maskCols,Plates.issueCols]

/-- Height cost characterized via probe (padding costs nothing). -/
lemma probe_eq (h : z.Client c) (full : m.Full U) (level : z.height U.zone = 0) (f) :
    z.height ((m.tube c f).preimage (U.pow z.Ports)).zone =
      z.costCart c f (m.spread U).zone := by
  rw [pocket h full]
  exact (z.Q.ht_isWeight.prod ..).trans
    ((congrArg (_ + ·) (m.reach_ht level _)).trans (add_zero _))

omit [Pages z] [z.G.Small Quota] in
lemma spread_bot (m : Marquee z) : m.spread ⊥ = ⊥ := by
  rw [spread,Sub.pow,Sub.pi_bot,Hom.image_bot]

lemma probe_zero (m : Marquee z) (h : z.Client c) (f) :
    z.height (m.tube c f).ker.zone = z.costCart c f ⊥ := by
  have full : m.Full ⊥ := by
    intro A; unfold Paddle.Stores; rw [spread_bot,Hom.image_bot]
  have q := probe_eq h full z.ht_den f
  rw [spread_bot,Sub.pow,Sub.pi_bot] at q
  exact q

end Marquee
end OAI.NumberTheory.RankCircuits.Square
