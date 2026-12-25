-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Jewels

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square
open Obj Cable

namespace Ask
variable {z : Plates false} {r : Scope z.toParams} (a : Ask z r)

def first (s p) : a.Chart p (z.Y₂ s p) :=
  (a.glaze _ p).via _ (a.total.ey₂_all s p)

theorem legal_first : Legal a.first := by unfold first; exact fun (I : Probe) => plot_fun fun (J : Probe) (r_1 : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → Slot) (a_1 : Plot x) => plot_fun fun (J_1 : Probe) (r_2 : NSA.Obj.El (↑J_1 ⟶ᵢ ↑J))
                                            (x_1 : NSA.Obj.El ↑J_1 → NSA.Obj.El (b a).P) (a_2 : Plot x_1) => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Booth.Facet.legal_via J_1) ‹Plot x_1›) (legal_auto
                                            (tinwire a) J_1)) (Plot.app (Plot.app (Sheets.legal_V₂ z.toSheets J_1) (legal_auto (Params.floorWide z.toParams) J_1)) ‹Plot x_1›)) (Plot.app (Plot.app (Plates.legal_Y₂ z J_1) (Plot.app
                                            (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (legal_glaze a J_1) (legal_auto (Params.floorWide z.toParams) J_1)) ‹Plot x_1›))
                                            (Plot.app (Plot.app (Plot.app (Plates.legal_ey₂ z J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) ‹Plot x_1›) (legal_auto
                                            (Params.floorWide z.toParams) J_1))) (plot_proof fun (i : NSA.Obj.El ↑J_1) => (fun {z : Plates false} {r : Scope z.toParams} (a : Ask z r) (s : Slot) (p : NSA.Obj.El (b a).P) =>
  a.total.ey₂_all s p) a (x (ieval r_2 i)) (x_1 i))

open Classical in
def gem (s p m) : a.Chart p (z.Y s p m) :=
  if h : z.Live s then
    ((a.first s p).sub (z.tray s p 0 m)).via _ (a.total.pour_all h p m)
  else
    (a.middle s.mu p).relabel (letI := a.pages; z.Y_off h p m)

theorem gem_off {s} (h : ¬ z.Live s) (p m) :
    (a.gem s p m).obj = a.sheets.Vy s.mu p := by
  rw [gem,dif_neg h,Booth.Facet.relabel_obj]; rfl

set_option maxRecDepth 100000 in
theorem legal_gem : Legal a.gem := by unfold gem; (set_option backward.isDefEq.respectTransparency false in
                                                            let q6 := internalSpace Dyn
                                                            let q10 := (b a).P
                                                            let q27 := z.toParams
                                                            have q52 := Booth.high (b a)
                                                            let q78 := Booth.Facet.space (b a)
                                                            have q83 := fun (q79 : Slot) (q80 : NSA.Obj.El q10) (q81 : Mode) (q82 : Params.Live q27 q79) => Total.pour_all (@total z r a) q82 q80 q81
                                                            have q130 := fun (q125 : Slot) (q126 : NSA.Obj.El q10) (q127 : Mode) (q128 : ¬Params.Live q27 q125) => @HotPage.Y_off _ _ (@Pages.toHotPage _ _ (@pages z r a)) _ q128 q126 q127
                                                            exact fun (q1 : Probe) => have q137 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : Plot q4) => have q135 := (fun (q7 : Probe)
                                                              (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El q10) (q11 : Plot q9) =>
                                                              have q133 : (∀ (q12 : Probe), ∀ (q13 : NSA.Obj.El (Arr q12.obj q7.obj)), ∀ (q14 : NSA.Obj.El q12.obj → Mode), (Plot q14) → @Plot q12 (fun i => Booth.Facet (b a) (q9
                                                                (ieval q13 i)) (tinwire a) (Plates.Y z (q4 (ieval q8 (ieval q13 i))) (q9 (ieval q13 i)) (q14 i))) q78 _ (fun (i : NSA.Obj.El q12.obj) => @dite (Booth.Facet (b a) (q9
                                                                (ieval q13 i)) (tinwire a) (Plates.Y z (q4 (ieval q8 (ieval q13 i))) (q9 (ieval q13 i)) (q14 i))) ((fun i => Params.Live q27 (q4 (ieval q8 (ieval q13 i)))) i)
                                                                (Classical.propDecidable (Params.Live q27 (q4 (ieval q8 (ieval q13 i))))) (fun h => Booth.Facet.via (Booth.Facet.sub (first a (q4 (ieval q8 (ieval q13 i))) (q9 (ieval q13 i)))
                                                                (Plates.tray z (q4 (ieval q8 (ieval q13 i))) (q9 (ieval q13 i)) 0 (q14 i))) (Plates.pour z (q4 (ieval q8 (ieval q13 i))) (q9 (ieval q13 i)) 0 (q14 i)) (q83 (q4 (ieval q8
                                                                (ieval q13 i))) (q9 (ieval q13 i)) (q14 i) h)) (fun h => Booth.Facet.relabel (middle a (Slot.mu (q4 (ieval q8 (ieval q13 i)))) (q9 (ieval q13 i))) (q130 (q4 (ieval q8
                                                                (ieval q13 i))) (q9 (ieval q13 i)) (q14 i) h)))) := (fun (q12 : Probe) (q13 : NSA.Obj.El (Arr q12.obj q7.obj)) (q14 : NSA.Obj.El q12.obj → Mode) (q15 : Plot q14) =>
                                                              have q16 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q12 :); have q19 := (fun (q17 : NSA.Obj.El q12.obj) => HB.b._proof_1 (Slot.I (q4
                                                              (ieval q8 (ieval q13 q17)))) :); have q21 := (fun (q20 : NSA.Obj.El q12.obj) => Slot.I._proof_1 (q4 (ieval q8 (ieval q13 q20))) :); have q22 := (Plot.app
                                                              (@legal_ieval_const q12.obj q7.obj q13 q12) (plot_id q12) :); have q23 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q12) q22 :); have q24 := (Transfer.Prog.plot_push _
                                                              (fun ρ => Stamp) q16 (Plot.app (Plot.asLegal q5 q12) q23) :); have q25 := (@Transfer.Prog.plot_push _ _ (fun ρ => RankCircuits.Band) _ _ (fun i => Slot.I (q4 (ieval q8
                                                              (ieval q13 i)))) q16 (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 q24) :); have q26 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.b (q4 (ieval q8
                                                              (ieval q13 i)))) q16 (@Transfer.Prog.plot_read _ _ _ _ _ _ q19 q25) :); have q28 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) (Params.slotCap q27) q12 :);
                                                              have q29 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q26 q28) :); have q32 := (fun (q30 : NSA.Obj.El q12.obj) =>
                                                              @instInvHy._proof_1 ℝ Real.instInv (Slot.a (q4 (ieval q8 (ieval q13 q30)))) :); have q35 := (fun (q33 : NSA.Obj.El q12.obj) => HB.a._proof_1 (Slot.I (q4 (ieval q8
                                                              (ieval q13 q33)))) :); have q36 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.a (q4 (ieval q8 (ieval q13 i)))) q16
                                                              (@Transfer.Prog.plot_read _ _ _ _ _ _ q35 q25) :); have q37 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q16 (@Transfer.Prog.plot_read _ _ _ _ _ _ q32 q36) :);
                                                              have q38 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q37 q28) :); have q40 := (fun (q39 : NSA.Obj.El q12.obj) =>
                                                              Slot.t._proof_1 (q4 (ieval q8 (ieval q13 q39))) :); have q41 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.t (q4 (ieval q8 (ieval q13 i)))) q16
                                                              (@Transfer.Prog.plot_read _ _ _ _ _ _ q40 q24) :); have q42 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q41 q28) :);
                                                              have q43 := (Plot.app (Plot.app (legal_and q12) q29) (Plot.app (Plot.app (legal_and q12) q38) q42) :); have q76 := (fun (q44 : Probe) (q45 : NSA.Obj.El (Arr q44.obj q12.obj))
                                                              (q46 : ∀ (j : NSA.Obj.El q44.obj), Params.Live q27 (q4 (ieval q8 (ieval q13 (ieval q45 j))))) (q47 : Plot q46) => have q48 := (Plot.app
                                                              (@legal_ieval_const q44.obj q12.obj q45 q44) (plot_id q44) :); have q49 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q44) q48 :); have q50 := (Plot.app
                                                              (@Booth.Facet.legal_via (b a) q44) (Plot.app (Plot.asLegal q11 q44) q49) :); have q51 := (@legal_auto _ _ _ (@Cable.instAllLegal (Booth.reel (b a))) (tinwire a) q44 :);
                                                              have q53 := (@Sub.legal_obj ((b a).G) ((b a).K) ((b a).Q.H) q44 :); have q54 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q44) q49 :); have q55 := (Plot.app
                                                              (@Plates.legal_Y₂ false z q44) (Plot.app (Plot.asLegal q5 q44) q54) :); have q56 := (Plot.app q55 (Plot.app (Plot.asLegal q11 q44) q49) :); have q57 := (Plot.app
                                                              (@Plates.legal_tray false z q44) (Plot.app (Plot.asLegal q5 q44) q54) :); have q58 := (Plot.app q57 (Plot.app (Plot.asLegal q11 q44) q49) :); have q59 := (@legal_auto _ _ _
                                                              (NSA.instAllLegalEl (fixed ℕ)) 0 q44 :); have q60 := (Plot.app (Plot.app q58 q59) (Plot.app (Plot.asLegal q15 q44) q48) :); have q61 := (Plot.app (Plot.app q50 q51) (Plot.app
                                                              (Plot.app q53 q56) q60) :); have q62 := (Plot.app (@Plates.legal_Y false z q44) (Plot.app (Plot.asLegal q5 q44) q54) :); have q63 := (Plot.app q62 (Plot.app
                                                              (Plot.asLegal q11 q44) q49) :); have q64 := (Plot.app q63 (Plot.app (Plot.asLegal q15 q44) q48) :); have q65 := (Plot.app (@Booth.Facet.legal_sub (b a) q44) (Plot.app
                                                              (Plot.asLegal q11 q44) q49) :); have q66 := (Plot.app (@legal_first z r a q44) (Plot.app (Plot.asLegal q5 q44) q54) :); have q67 := (Plot.app q66 (Plot.app
                                                              (Plot.asLegal q11 q44) q49) :); have q68 := (Plot.app (Plot.app (Plot.app (Plot.app q65 q51) q56) q67) q60 :); have q69 := (Plot.app (@Plates.legal_pour false z q44) (Plot.app
                                                              (Plot.asLegal q5 q44) q54) :); have q70 := (Plot.app q69 (Plot.app (Plot.asLegal q11 q44) q49) :); have q71 := (Plot.app (Plot.app q70 q59) (Plot.app
                                                              (Plot.asLegal q15 q44) q48) :); have q74 := (fun (q72 : NSA.Obj.El q44.obj) => Total.pour_all (@total z r a) (q46 q72) (q9 (ieval q13 (ieval q45 q72))) (q14 (ieval q45 q72)) :);
                                                              (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app (Plot.app q61 q64) q68) q71) q74 (@plot_proof q44 _ q74) :) :); let q77 := (fun i => Params.Live q27 (q4 (ieval q8
                                                              (ieval q13 i))) :); have q84 := (@plot_fun q12 q77 (fun i x => Booth.Facet (b a) (q9 (ieval q13 i)) (tinwire a) (Plates.Y z (q4 (ieval q8 (ieval q13 i))) (q9 (ieval q13 i))
                                                              (q14 i))) (trivialSpace Unit) q78 (fun i => instLawTrivialSpaceUnit (Params.Live q27 (q4 (ieval q8 (ieval q13 i))))) (fun i x => Booth.Facet.instLawSpace) (fun i h =>
                                                              Booth.Facet.via (Booth.Facet.sub (first a (q4 (ieval q8 (ieval q13 i))) (q9 (ieval q13 i))) (Plates.tray z (q4 (ieval q8 (ieval q13 i))) (q9 (ieval q13 i)) 0 (q14 i)))
                                                              (Plates.pour z (q4 (ieval q8 (ieval q13 i))) (q9 (ieval q13 i)) 0 (q14 i)) (q83 (q4 (ieval q8 (ieval q13 i))) (q9 (ieval q13 i)) (q14 i) h)) q76 :); have q124 := (fun
                                                              (q85 : Probe) (q86 : NSA.Obj.El (Arr q85.obj q12.obj)) (q87 : ∀ (j : NSA.Obj.El q85.obj), ¬Params.Live q27 (q4 (ieval q8 (ieval q13 (ieval q86 j))))) (q88 : Plot q87) =>
                                                              have q89 := (@legal_auto _ _ _ (@Cable.instAllLegal (Booth.reel (b a))) (tinwire a) q85 :); have q90 := (Plot.app (@Booth.Facet.legal_relabel (b a) q85) q89 :);
                                                              have q91 := (Plot.app (@legal_ieval_const q85.obj q12.obj q86 q85) (plot_id q85) :); have q92 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q85) q91 :);
                                                              have q93 := (Plot.app q90 (Plot.app (Plot.asLegal q11 q85) q92) :); have q96 := (fun (q94 : NSA.Obj.El q85.obj) => @instMulHy._proof_1 ℝ Real.instMul (Slot.t (q4 (ieval q8
                                                              (ieval q13 (ieval q86 q94))))) (Slot.ell (q4 (ieval q8 (ieval q13 (ieval q86 q94))))) :); have q97 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                              (Option Unit))) Transfer.Prog.empty q85 :); have q100 := (fun (q98 : NSA.Obj.El q85.obj) => Slot.t._proof_1 (q4 (ieval q8 (ieval q13 (ieval q86 q98)))) :); have q101 := (Plot.app
                                                              (@legal_ieval_const q7.obj q2.obj q8 q85) q92 :); have q102 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q97 (Plot.app (Plot.asLegal q5 q85) q101) :);
                                                              have q103 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.t (q4 (ieval q8 (ieval q13 (ieval q86 i))))) q97 (@Transfer.Prog.plot_read _ _ _ _ _ _ q100 q102) :);
                                                              have q106 := (fun (q104 : NSA.Obj.El q85.obj) => HB.ell._proof_1 (Slot.I (q4 (ieval q8 (ieval q13 (ieval q86 q104))))) :); have q109 := (fun (q107 : NSA.Obj.El q85.obj) =>
                                                              Slot.I._proof_1 (q4 (ieval q8 (ieval q13 (ieval q86 q107)))) :); have q110 := (@Transfer.Prog.plot_push _ _ (fun ρ => RankCircuits.Band) _ _ (fun i => Slot.I (q4 (ieval q8
                                                              (ieval q13 (ieval q86 i))))) q97 (@Transfer.Prog.plot_read _ _ _ _ _ _ q109 q102) :); have q111 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.ell (q4 (ieval q8
                                                              (ieval q13 (ieval q86 i))))) q103 (@Transfer.Prog.plot_read _ _ _ _ _ _ q106 q110) :); have q112 := (@Plot.app _ _ _ _ _ _ _ _ (@Sheets.legal_Vy false z.toSheets q85) (fun i =>
                                                              Slot.mu (q4 (ieval q8 (ieval q13 (ieval q86 i))))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q96 q111) :); have q113 := (Plot.app q112 (Plot.app (Plot.asLegal q11 q85) q92) :);
                                                              have q114 := (Plot.app (@Plates.legal_Y false z q85) (Plot.app (Plot.asLegal q5 q85) q101) :); have q115 := (Plot.app q114 (Plot.app (Plot.asLegal q11 q85) q92) :);
                                                              have q116 := (Plot.app q115 (Plot.app (Plot.asLegal q15 q85) q91) :); have q117 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_middle z r a q85) (fun i => Slot.mu (q4 (ieval q8 (ieval q13
                                                              (ieval q86 i))))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q96 q111) :); have q118 := (Plot.app q117 (Plot.app (Plot.asLegal q11 q85) q92) :); have q119 := (Plot.app (Plot.app
                                                              (Plot.app q93 q113) q116) q118 :); have q122 := (fun (q120 : NSA.Obj.El q85.obj) => @HotPage.Y_off _ _ (@Pages.toHotPage _ _ (@pages z r a)) _ (q87 q120) (q9 (ieval q13
                                                              (ieval q86 q120))) (q14 (ieval q86 q120)) :); (@Plot.app _ _ _ _ _ _ _ _ q119 q122 (@plot_proof q85 _ q122) :) :); have q131 := (@plot_fun q12 (fun i => ¬Params.Live q27 (q4
                                                              (ieval q8 (ieval q13 i)))) (fun i x => Booth.Facet (b a) (q9 (ieval q13 i)) (tinwire a) (Plates.Y z (q4 (ieval q8 (ieval q13 i))) (q9 (ieval q13 i)) (q14 i)))
                                                              (trivialSpace Unit) q78 (fun i => instLawTrivialSpaceUnit ¬Params.Live q27 (q4 (ieval q8 (ieval q13 i)))) (fun i x => Booth.Facet.instLawSpace) (fun i h => Booth.Facet.relabel
                                                              (middle a (Slot.mu (q4 (ieval q8 (ieval q13 i)))) (q9 (ieval q13 i))) (q130 (q4 (ieval q8 (ieval q13 i))) (q9 (ieval q13 i)) (q14 i) h)) q124 :); (@plot_dite _ _ _ _ q77
                                                              (fun i => Classical.propDecidable (Params.Live q27 (q4 (ieval q8 (ieval q13 i))))) _ _ q43 q84 q131 :) :); (@plot_fun q7 (fun i => Mode) (fun i x => Chart a (q9 i) (Plates.Y z
                                                              (q4 (ieval q8 i)) (q9 i) x)) q6 q78 (fun i => instLawElInternalSpaceDyn (fixed Gauge)) (fun i x => Booth.Facet.instLawSpace) (fun (i : NSA.Obj.El q7.obj) => fun (m : Mode) =>
                                                              @dite (Chart a (q9 i) (Plates.Y z (q4 (ieval q8 i)) (q9 i) m)) (Params.Live q27 (q4 (ieval q8 i))) (Classical.propDecidable (Params.Live q27 (q4 (ieval q8 i)))) (fun h =>
                                                              Booth.Facet.via (Booth.Facet.sub (first a (q4 (ieval q8 i)) (q9 i)) (Plates.tray z (q4 (ieval q8 i)) (q9 i) 0 m)) (Plates.pour z (q4 (ieval q8 i)) (q9 i) 0 m) (q83 (q4
                                                              (ieval q8 i)) (q9 i) m h)) (fun h => Booth.Facet.relabel (middle a (Slot.mu (q4 (ieval q8 i))) (q9 i)) (q130 (q4 (ieval q8 i)) (q9 i) m h))) q133 :) :); (@plot_fun q2 (fun i =>
                                                              NSA.Obj.El q10) (fun i x => (m : Mode) → Chart a x (Plates.Y z (q4 i) x m)) q6 (Space.hom q6 q78) (fun i => instLawElInternalSpaceDyn q10) (fun i x => instLawForallHom) (fun
                                                              (i : NSA.Obj.El q2.obj) => fun (p : NSA.Obj.El q10) => fun (m : Mode) => @dite (Chart a p (Plates.Y z (q4 i) p m)) (Params.Live q27 (q4 i)) (Classical.propDecidable
                                                              (Params.Live q27 (q4 i))) (fun h => Booth.Facet.via (Booth.Facet.sub (first a (q4 i) p) (Plates.tray z (q4 i) p 0 m)) (Plates.pour z (q4 i) p 0 m) (q83 (q4 i) p m h)) (fun h =>
                                                              Booth.Facet.relabel (middle a (Slot.mu (q4 i)) p) (q130 (q4 i) p m h))) q135 :) :);
                                                              (@plot_fun q1 (fun i => Slot) (fun i x => (p : NSA.Obj.El q10) → (m : Mode) → Chart a p (Plates.Y z x p m)) q6 (Space.hom q6 (Space.hom q6 q78)) (fun i =>
                                                                 instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q1.obj) => fun (s : Slot) => fun (p : NSA.Obj.El q10) => fun (m : Mode) => @dite
                                                                 (Chart a p (Plates.Y z s p m)) (Params.Live q27 s) (Classical.propDecidable (Params.Live q27 s)) (fun h => Booth.Facet.via (Booth.Facet.sub (first a s p)
                                                                 (Plates.tray z s p 0 m)) (Plates.pour z s p 0 m) (q83 s p m h)) (fun h => Booth.Facet.relabel (middle a (Slot.mu s) p) (q130 s p m h))) q137 :))

def face (s t p) : a.Chart p (z.Lens s t p) :=
  (a.gem s p .canon).via _ (a.total.lo_all s t p)

theorem legal_face : Legal a.face := by unfold face; exact fun (I : Probe) => plot_fun fun (J : Probe) (r_1 : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → Slot) (a_1 : Plot x) => plot_fun fun (J_1 : Probe) (r_2 : NSA.Obj.El (↑J_1 ⟶ᵢ ↑J))
                                          (x_1 : NSA.Obj.El ↑J_1 → Slot) (a_2 : Plot x_1) => plot_fun fun (J_2 : Probe) (r_3 : NSA.Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : NSA.Obj.El ↑J_2 → NSA.Obj.El (b a).P) (a_3 : Plot x_2) => Plot.app (Plot.app
                                          (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Booth.Facet.legal_via J_2) ‹Plot x_2›) (legal_auto (tinwire a) J_2)) (Plot.app (Plot.app (Plot.app (Plates.legal_Y z J_2) (Plot.app
                                          (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) ‹Plot x_2›) (legal_auto Mode.canon J_2))) (Plot.app (Plot.app (Plot.app
                                          (Plates.legal_Lens z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2)
                                          (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) ‹Plot x_2›)) (Plot.app (Plot.app (Plot.app (legal_gem a J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2)
                                          (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) ‹Plot x_2›) (legal_auto Mode.canon J_2))) (Plot.app (Plot.app (Plot.app (Plates.legal_lo z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2)
                                          (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2)
                                          (plot_id J_2)))) ‹Plot x_2›)) (plot_proof fun (i : NSA.Obj.El ↑J_2) => (fun {z : Plates false} {r : Scope z.toParams} (a : Ask z r) (s t : Slot) (p : NSA.Obj.El (b a).P) => a.total.lo_all s t p) a
  (x (ieval r_2 (ieval r_3 i))) (x_1 (ieval r_3 i)) (x_2 i))

def tab (s p m) := a.b.tune.score (z.cost s p m)

theorem fits_cost (s p m) : a.b.tune.Fits (z.cost s p m) := by
  have h : |z.cost s p m / z.unit| ≤ z.B ^ 2 := by
    rw [abs_div,abs_of_pos a.pos,div_le_iff₀ a.pos,mul_comm]
    exact a.total.cost_all s p m
  rw [abs_le,sq] at h
  change r.L.Mod (z.cost s p m / z.unit).val
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toChassis
   let q3 := q2.toSettings
   let q4 := q3.G
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.two q7
   let q9 := Scale.R.val (Plates.cost z s p m) / Scale.R.val (Chassis.unit q2)
   let q10 := Params.B q2.toParams
   let q11 := Scale.R.val q10
   let q12 := q11 * q11
   let q14 := Scale.v q4
   let q15 := q3.bar
   let q16 := Tropic.Step.one q7
   have q17 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q18 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.u) q15 q16) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q3))
   let q19 := Scale.v q3.r
   have q20 := Tropic.Step.cmp_link q7 q19 q15 q16 (And.left q17) (Tropic.Step.cmp_z _ _ _ _ q18)
   let q22 := Tropic.Op.sub q7 q9 q12
   let q23 := q15 - Scale.R.val (Scale.res q4 q15)
   let q24 : (Tropic.Basis q7) := { base := 17, env := Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q12) (Tropic.fork q7 1 (fun h => q9) fun h => q22)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => q16) fun h => q11)
                                      (Tropic.fork q7 5 (fun h => q15) fun h => Scale.v q3.h))) (Tropic.fork q7 9 (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) (Tropic.fork q7 8 (fun h => Scale.v r.L) fun h =>
     Tropic.Step.cost q7 (Scale.v r.L))) (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => q23) fun h => -Scale.R.val (q10 * q10)) (Tropic.fork q7 12 (fun h => Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 (-Scale.R.val (q10 * q10)) q9))) }
   have q28 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 11 _ 17 rfl rfl) q12 _ (Tropic.spot_intro q7 q24 0 q12 17 rfl rfl) _ _
     (@Tropic.spot_intro q7 q24 12 _ 17 rfl rfl) (@Tropic.Op.negRow q7 q12)))
   have q29 := Tropic.spot_intro q7 q24 12 (Tropic.Step.zero q7) 17 rfl rfl
   have q30 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q7))
   have q39 := Tropic.spot_intro q7 q24 11 (-Scale.R.val (q10 * q10)) 17 rfl rfl
   have q44 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q24 3 q16 17 rfl rfl)
   let q45 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v r.L) q19) (Scale.v q3.h)
   have q46 := Tropic.Mag.ofUnit _ _ q45 _ (Tropic.Mag.negUnit _ _ _ q44)
   have q48 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q45 _ _ (@Tropic.Mag.rootMark q7 q45))
   have q49 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 5 q15 17 rfl rfl) _ _ (Tropic.spot_intro q7 q24 3 q16 17 rfl rfl) (And.left q17) (Tropic.Step.cmp_z _ _ _ _ q18) q48
   have q58 := @Iff.mp _ (¬Tropic.Cmp q7 q19 (Scale.v q3.h) q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q17))
   have q59 := Tropic.Mag.weak _ _ _ q8 _ _ (@Tropic.spot_intro q7 q24 6 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 7 _ 17 rfl rfl) (@Tropic.Step.cost_lb q7 _) (Tropic.Step.cmp_z _ _ _ _ q58) (Tropic.Mag.twoMark q7 q45)
   have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q24 q45 _ _ (@Tropic.spot_intro q7 q24 7 _ 17 rfl rfl) (@Tropic.Mag.rightMark q7 q45 _ _ (@Tropic.Mag.rootMark q7 q45))) _ q59
   have q61 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q44) _ q60
   have q62 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 3 q16 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 6 _ 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q17))) q20 _ q61
     (@Tropic.checked q7 q24 _ 17 rfl rfl)
   have q63 := Tropic.spot_intro q7 q24 8 (Scale.v r.L) 17 rfl rfl
   have q64 := Tropic.spot_intro q7 q24 9 (Tropic.Step.cost q7 (Scale.v r.L)) 17 rfl rfl
   have q65 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q45 _ _ (@Tropic.Mag.rootMark q7 q45))
   have q66 := Tropic.Mag.weak _ _ _ q8 _ _ q63 _ _ q64 (Tropic.Step.cost_lb q7 (Scale.v r.L)) (@Tropic.Step.cmp_z q7 _ _ q16 (@Iff.mp _ _ (@Iff.refl _) (@Scope.bigger _ r))) (Tropic.Mag.twoMark q7 q45)
   have q67 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q64 q65) _ q66
   have q68 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q44) _ q67
   have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 3 q16 17 rfl rfl) _ _ q63 (@Iff.mp _ _ (@Iff.refl _) (@Scope.bigger _ r)) q20 _ q68 (@Tropic.checked q7 q24 _ 17 rfl rfl)
   have q80 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 q23 _ (@Tropic.spot_intro q7 q24 10 q23 17 rfl rfl) q11 _ (Tropic.spot_intro q7 q24 4 q11 17 rfl rfl) q15 _
     (Tropic.spot_intro q7 q24 5 q15 17 rfl rfl) (@Tropic.Op.subRow q7 q15 q11)))
   have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q24 _ _ q39 q12 _ (Tropic.spot_intro q7 q24 0 q12 17 rfl rfl) _ _ q29 (@Tropic.Op.negRow q7 q12)) _ (@Tropic.Lin.rzPlus q7 q24 _ (@Tropic.Lin.radd q7 q24 _ _
     (@Tropic.spot_intro q7 q24 13 _ 17 rfl rfl) q9 _ (Tropic.spot_intro q7 q24 1 q9 17 rfl rfl) _ _ q39 (@Tropic.Op.subRow q7 _ q9)) _ (@Tropic.Lin.radd q7 q24 q22 _ (Tropic.spot_intro q7 q24 2 q22 17 rfl rfl) q12 _
     (Tropic.spot_intro q7 q24 0 q12 17 rfl rfl) q9 _ (Tropic.spot_intro q7 q24 1 q9 17 rfl rfl) (@Tropic.Op.subRow q7 q9 q12)))
   have q92 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q7))
   have q93 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q91) (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q29 q92)
   have q96 := Tropic.spot_intro q7 q24 13 (Tropic.Op.sub q7 (-Scale.R.val (q10 * q10)) q9) 17 rfl rfl
   have q97 := @Iff.mp (Scale.R.val (-(q10 * q10)) ≤ Scale.R.val (Plates.cost z s p m / Chassis.unit q2)) (Tropic.Good q7 true true (Tropic.Op.sub q7 (-Scale.R.val (q10 * q10)) q9)) (@Tropic.Op.leSub q7 _ q9) (@Iff.mp _ _ (@RTrop.le q4 _ _)
     (@And.left _ _ h))
   have q115 := fun (q1 : ¬Scale.Mod r.L (Scale.R.val (Plates.cost z s p m / Chassis.unit q2))) => have q89 := (fun (q5 : Tropic.Cmp q7 q8 q9 q12) => have q21 := (Tropic.Step.cmp_link _ _ _ _ q5 (Tropic.Step.cmp_z q7
     (Scale.v r.L) q9 q16 q1) :); have q25 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q24 4 q11 17 rfl rfl) _ _ (Tropic.spot_intro q7 q24 4 q11 17 rfl rfl) _ _ (Tropic.spot_intro q7 q24 0 q12 17 rfl rfl) (@Eq.refl
     (Hy ℝ) q12) q21 :); have q26 := (Tropic.Mag.ofUnit _ _ q14 _ (Tropic.Mag.negUnit _ _ _ q25) :); have q35 := (fun (q32 : Tropic.Good q7 true true q12) => have q33 := (Tropic.Step.sign_zero _ _ (Tropic.Step.square q7 q11 q12 rfl) q32 :);
     (Tropic.Step.cmp_link _ _ _ _ q5 (Tropic.Step.cmp_z q7 (Scale.v r.L) q9 q16 q1) q33 :) :); have q37 := (fun (q27 : ¬Tropic.Promo q7 false q12 (-Scale.R.val (q10 * q10))) => have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 12))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q29 q30) (Tropic.Pack.spot (Nat.pow 17 11)) (@Tropic.Lin.ofNotPromo q7 q24 q12 _ _ _ (@Tropic.spot_intro q7 q24 11 _ 17 rfl rfl) q27) :);
     (Tropic.Lin.finish q7 q24 true q12 true (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro q7 q24 0 q12 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11))
     (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12))) (Tropic.Pack.spot (Nat.pow 17 11))))
     (Tropic.Lin.plus _ _ _ _ _ q28 _ q31) 0 (@Tropic.checked q7 q24 _ 17 rfl rfl) q35 :) :); have q38 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q37) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ q39 _ _
     (Tropic.spot_intro q7 q24 3 q16 17 rfl rfl) (@Scale.R.mod q4 (-(q10 * q10))) (Tropic.Step.cmp_link _ q8 _ _ q38 q21) (Tropic.Mag.rootMark q7 q14) :); have q41 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q14 _
     (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 3 q16 17 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q26 _ q40) :); have q47 := (Tropic.Mag.plus _ _ _ _ q46 _ (Tropic.Mag.ofUnit _ _ q45 _ q25) :); have q52 := (fun
     (q50 : Tropic.Good q7 false false q11) => Tropic.Step.cmp_link _ _ _ _ q5 (Tropic.Step.cmp_z q7 (Scale.v r.L) q9 q16 q1) (Tropic.Step.prod_left q7 q11 q11 q12 rfl q50) :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q24 1 q9 17 rfl rfl) _ _ (Tropic.spot_intro q7 q24 0 q12 17 rfl rfl) q5 (Tropic.Step.cmp_z q7 (Scale.v r.L) q9 q16 q1) (Tropic.Mag.twoMark q7 q45) :); have q71 := (fun (q43 : Tropic.Cmp q7 q8 q11 q15) =>
     have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 4 q11 17 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 q15 17 rfl rfl) q43 q52 (Tropic.Mag.twoMark q7 q45) :); have q55 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ q53 2) _ q54 :); have q56 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q49 2) _ q55 :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 3 q16 17 rfl rfl) _ _
     (Tropic.spot_intro q7 q24 1 q9 17 rfl rfl) q1 q20 _ (Tropic.Mag.plus _ _ _ _ q47 _ q56) (@Tropic.checked q7 q24 _ 17 rfl rfl) :); have q70 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q57 q62) q69 :);
     (Tropic.Mag.finish _ _ q70 :) :); have q72 := (Tropic.Mag.strong _ _ q14 _ _ _ (Tropic.spot_intro q7 q24 5 q15 17 rfl rfl) _ _ (Tropic.spot_intro q7 q24 4 q11 17 rfl rfl) q71 (Tropic.Step.cmp_z _ _ _ _ q18) :);
     have q73 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q24 q14 q8 q12 _ (Tropic.spot_intro q7 q24 0 q12 17 rfl rfl) _ _ q39 q38 q21 (@Tropic.Mag.twoMark q7 q14)) _ (Tropic.Mag.times _ _ _ _ q72 2) :); have q76 := (fun
     (q13 : ¬Tropic.Cmp q7 q14 q15 q16) => have q42 := (Tropic.Mag.strong _ _ q14 _ _ _ (Tropic.spot_intro q7 q24 3 q16 17 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 q15 17 rfl rfl) q13 q20 :); have q74 := (Tropic.Mag.plus _ _ _ _ q41 _
     (Tropic.Mag.plus _ _ _ _ q42 _ q73) :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 3 q16 17 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 5 q15 17 rfl rfl) q13 q20 _ q74 (@Tropic.checked q7 q24 _ 17 rfl rfl) :);
     (Tropic.Mag.finish _ _ q75 :) :); have q77 := (Tropic.Op.impApp _ _ (@Scale.res_approx q4 _) (Classical.byContradiction q76) :); have q78 := (@Iff.mp _ (¬Tropic.Cmp q7 q14 q16 q23) (@Iff.refl _) q77 :);
     have q81 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q24 5 q15 17 rfl rfl) q71 :); have q85 := (fun (q79 : ¬Tropic.Cmp q7 q8 q11 q23) => have q82 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q7 q24 10 q23 17 rfl rfl) q79 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q81 (Tropic.Pack.spot (Nat.pow 17 10)) q82 :); (Tropic.Lin.finish q7 q24 false q11 true
     (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.spot_intro q7 q24 4 q11 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.spot (Nat.pow 17 10)))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q83) 0
     (@Tropic.checked q7 q24 _ 17 rfl rfl) q52 :) :); have q86 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q85) q52 :); have q87 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q7 q24 q14 _ q16 _
     (Tropic.spot_intro q7 q24 3 q16 17 rfl rfl) q15 _ (Tropic.spot_intro q7 q24 5 q15 17 rfl rfl) q18 q20) _ (@Tropic.Mag.plus q7 q24 q14 _ q72 _ (@Tropic.Mag.weak q7 q24 q14 q8 q11 _ (Tropic.spot_intro q7 q24 4 q11 17 rfl rfl) q23 _
     (Tropic.spot_intro q7 q24 10 q23 17 rfl rfl) (Classical.byContradiction q85) q52 (@Tropic.Mag.twoMark q7 q14))) :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 10 _ 17 rfl rfl) _ _
     (@Tropic.spot_intro q7 _ 3 _ 17 rfl rfl) q78 q86 _ q87 (@Tropic.checked q7 q24 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q88 :) :); have q101 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q7 q24 0 q12 17 rfl rfl) q89 :); have q106 := (fun (q100 : ¬Tropic.Cmp q7 q8 q9 q22) => have q102 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q24 2 q22 17 rfl rfl) q100 :);
     have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q101 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) q102 :); have q104 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q24 _ q9 _
     (@Tropic.Lin.radd q7 q24 q22 _ (Tropic.spot_intro q7 q24 2 q22 17 rfl rfl) q12 _ (Tropic.spot_intro q7 q24 0 q12 17 rfl rfl) q9 _ (Tropic.spot_intro q7 q24 1 q9 17 rfl rfl) (@Tropic.Op.subRow q7 q9 q12))) _ q103 :);
     (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro q7 q24 1 q9 17 rfl rfl) _ q104 0 (@Tropic.checked q7 q24 _ 17 rfl rfl) (Tropic.Step.cmp_z q7 (Scale.v r.L) q9 q16 q1) :) :); have q109 := (fun
     (q99 : Tropic.Good q7 true false q22) => have q107 := (Tropic.Step.sign_zero _ _ q99 (@Iff.mp _ _ (@Tropic.Op.leSub q7 q9 q12) (@Iff.mp _ _ (@RTrop.le q4 _ _) (@And.right _ _ h))) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q106) (Tropic.Step.cmp_z q7 (Scale.v r.L) q9 q16 q1) q107 :) :); have q111 := (fun (q90 : ¬Tropic.Cmp q7 q8 q22 q12) => have q94 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q7 q24 0 q12 17 rfl rfl) q90 :); have q95 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q94 2 :); have q98 := (Tropic.Lin.plus _ _ _ _ _ q95 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 13))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q96 q97) :); (Tropic.Lin.finish q7 q24 true q22 false (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.spot_intro q7 q24 2 q22 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 13)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 0)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))))) (Tropic.Pack.spot (Nat.pow 17 12))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) 2) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 13))))) (Tropic.Lin.plus _ _ _ _ _ q93 _ q98) 0 (@Tropic.checked q7 q24 _ 17 rfl rfl) q109 :) :); have q112 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) (Tropic.Step.cmp_z q7
     (Scale.v r.L) q9 q16 q1) :); have q113 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q111) q112 :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) _ _
     (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) q89 q113 _ (@Tropic.Mag.plus q7 q24 q8 _ (@Tropic.Mag.weak q7 q24 q8 q8 q9 _ (Tropic.spot_intro q7 q24 1 q9 17 rfl rfl) q22 _ (Tropic.spot_intro q7 q24 2 q22 17 rfl rfl)
     (Classical.byContradiction q106) (Tropic.Step.cmp_z q7 (Scale.v r.L) q9 q16 q1) (@Tropic.Mag.rootMark q7 q8)) _ (@Tropic.Mag.weak q7 q24 q8 q8 q22 _ (Tropic.spot_intro q7 q24 2 q22 17 rfl rfl) q12 _
     (Tropic.spot_intro q7 q24 0 q12 17 rfl rfl) (Classical.byContradiction q111) q112 (@Tropic.Mag.rootMark q7 q8))) (@Tropic.checked q7 q24 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q114 :)
   exact Classical.byContradiction q115)

theorem span_cost (s p m) : a.b.tune.Span (z.cost s p m) (a.tab s p m) :=
  (a.fits_cost s p m).span

theorem legal_tab : Legal a.tab := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Slot), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → HPrime), Plot x_1 → ∀ (x_2 : NSA.Obj.El ↑I → Mode), Plot x_2 → Plot fun i => tab a (x i) (x_1 i) (x_2 i) from fun I => plot_fun fun J r_1 x a_1 =>
    plot_fun fun J_1 r_2 x_1 a_2 => plot_fun fun J_2 r x_2 a => h J_2 (fun j => x (ieval r_2 (ieval r j))) (Plot.reindex (Plot.reindex ‹Plot x› r_2) r) (fun j => x_1 (ieval r j)) (Plot.reindex ‹Plot x_1› r) x_2 ‹Plot x_2›
  refine fun P s hs p hp m hm => (?_ : Plot fun i => tab a (s i) (p i) (m i))
  exact plot_iff_legal.mpr (Tune.legal_score (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plates.legal_cost z J) (Plot.app (Plot.asLegal hs J) ‹Plot x›)) (Plot.app (Plot.asLegal hp J) ‹Plot x›)) (Plot.app
    (Plot.asLegal hm J) ‹Plot x›)) (fun _ => a.fits_cost ..))

end Ask
