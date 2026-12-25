-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.PlateBuild.Line

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.PlateBuild
open OAI.NumberTheory.RankCircuits NSA Growth Engine HX Little
set_option synthInstance.maxSize 4096

open Scale
attribute [local implicit_reducible] Knobs.prod Knobs.pi font
variable {D G : Scale} {kx : Sig G} {C : HX G kx} {h : D ≤ G} {X : C.Obj}
variable {p : Plate h X}
variable {A B R T : Wire D}

section
variable {I : NSA.Obj.{0}} [D.Small I] [G.Small I]
variable (u : I → (on h X R).Sub)

/-- Meet via product and diagonal pullback (for legal families). -/
def inter : (on h X R).Sub :=
  (run h X (diag I R)).preimage
    ((onPi h X (fun _ : I => R) (by exact fun I_1 => plot_fun fun J r x a => legal_auto R J)).hom.preimage (.pi u))

set_option maxRecDepth 100000 in
lemma legal_inter : Legal (@inter D G kx C h X) := by unfold inter; (set_option backward.isDefEq.respectTransparency false in
                                                                              let q6 := internalSpace Dyn
                                                                              let q23 := internalSpace Dyn
                                                                              have q107 := fun {q98 : Little.Wire D} {q99 : Obj} (q100 : Probe) => have q105 := (fun (q101 : Probe) (q102 : NSA.Obj.El (NSA.Arr q101.obj q100.obj))
                                                                                (q103 : NSA.Obj.El q101.obj → NSA.Obj.El q99) (q104 : Plot q103) => @legal_auto _ _ _ (@instAllLegalWire D) q98 q101 :);
                                                                                (@plot_fun q100 (fun i => NSA.Obj.El q99) (fun i x => Little.Wire D) q23 q6 (fun i => instLawElInternalSpaceDyn q99) (fun i x => instLawWireInternalSpaceDyn)
                                                                                   (fun i x => q98) q105 :)
                                                                              let q110 := Space.hom (Space.hom q23 C.zoneSpace) C.zoneSpace
                                                                              let q113 := Space.hom (trivialSpace Unit) q110
                                                                              let q116 := Space.hom (trivialSpace Unit) q113
                                                                              exact fun (q1 : Probe) => have q118 := (fun (q2 : Probe) (q3 : NSA.Obj.El (NSA.Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Little.Wire D) (q5 : Plot q4) =>
                                                                                have q115 := (fun (q7 : Probe) (q8 : NSA.Obj.El (NSA.Arr q7.obj q2.obj)) (q9 : NSA.Obj.El.{3} (Probe.obj q7) → Obj.{0}) (q10 : Plot q9) => have q112 := (fun
                                                                                (q11 : Probe) (q12 : NSA.Obj.El (NSA.Arr q11.obj q7.obj)) (q13 : ∀ (j : NSA.Obj.El q11.obj), Scale.Small D (q9 (ieval q12 j))) (q14 : Plot q13) =>
                                                                                have q109 := (fun (q15 : Probe) (q16 : NSA.Obj.El (NSA.Arr q15.obj q11.obj)) (q17 : ∀ (j : NSA.Obj.El q15.obj), Scale.Small G (q9 (ieval q12 (ieval q16 j))))
                                                                                (q18 : Plot q17) => have q97 := (fun (q19 : Probe) (q20 : NSA.Obj.El (NSA.Arr q19.obj q15.obj)) (q21 : (j : NSA.Obj.El q19.obj) → NSA.Obj.El (q9 (ieval q12
                                                                                (ieval q16 (ieval q20 j)))) → Obj.Sub (on h X (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 j))))))) (q22 : Plot q21) => have q25 := (@Plot.app _ _ _ _ _ _ _ _
                                                                                (@legal_on G kx C D q19) (fun (q24 : NSA.Obj.El q19.obj) => h) (plot_proof (fun (q24 : NSA.Obj.El q19.obj) => h)) :); have q26 := (@legal_auto _ _ _
                                                                                (@Obj.instAllLegal G kx C) X q19 :); have q27 := (Plot.app (@legal_ieval_const q19.obj q15.obj q20 q19) (plot_id q19) :); have q28 := (Plot.app
                                                                                (@legal_ieval_const q15.obj q11.obj q16 q19) q27 :); have q29 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q19) q28 :); have q30 := (Plot.app
                                                                                (@legal_ieval_const q7.obj q2.obj q8 q19) q29 :); have q31 := (Plot.app (Plot.app q25 q26) (Plot.app (Plot.asLegal q5 q19) q30) :); have q32 := (Plot.app
                                                                                (@legal_pi D q19) (Plot.app (Plot.asLegal q10 q19) q29) :); have q34 := (fun (q33 : NSA.Obj.El q19.obj) => q13 (ieval q16 (ieval q20 q33)) :);
                                                                                have q35 := (@Plot.app _ _ _ _ _ _ _ _ q32 q34 (@plot_proof q19 _ q34) :); have q45 := (fun (q36 : Probe) (q37 : NSA.Obj.El (NSA.Arr q36.obj q19.obj))
                                                                                (q38 : (j : NSA.Obj.El q36.obj) → NSA.Obj.El (q9 (ieval q12 (ieval q16 (ieval q20 (ieval q37 j)))))) (q39 : Plot q38) => have q40 := (Plot.app
                                                                                (@legal_ieval_const q36.obj q19.obj q37 q36) (plot_id q36) :); have q41 := (Plot.app (@legal_ieval_const q19.obj q15.obj q20 q36) q40 :); have q42 := (Plot.app
                                                                                (@legal_ieval_const q15.obj q11.obj q16 q36) q41 :); have q43 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q36) q42 :); have q44 := (Plot.app
                                                                                (@legal_ieval_const q7.obj q2.obj q8 q36) q43 :); (Plot.app (Plot.asLegal q5 q36) q44 :) :); have q46 := (@plot_fun q19 (fun i => NSA.Obj.El (q9 (ieval q12
                                                                                (ieval q16 (ieval q20 i))))) (fun i x => Little.Wire D) q23 q6 (fun i => instLawElInternalSpaceDyn (q9 (ieval q12 (ieval q16 (ieval q20 i))))) (fun i x =>
                                                                                instLawWireInternalSpaceDyn) (fun i x => q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 i))))) q45 :); have q47 := (Plot.app (Plot.app
                                                                                (@Hom.legal_preimage G kx C q19) q31) (Plot.app (Plot.app q25 q26) (Plot.app q35 q46)) :); have q48 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_run G kx C D q19) (fun
                                                                                (q24 : NSA.Obj.El q19.obj) => h) (plot_proof (fun (q24 : NSA.Obj.El q19.obj) => h)) :); have q49 := (Plot.app (Plot.app q48 q26) (Plot.app
                                                                                (Plot.asLegal q5 q19) q30) :); have q50 := (Plot.app (@legal_diag D q19) (Plot.app (Plot.asLegal q10 q19) q29) :);
                                                                                have q51 := (@Plot.app _ _ _ _ _ _ _ _ q50 q34 (@plot_proof q19 _ q34) :); have q52 := (Plot.app q51 (Plot.app (Plot.asLegal q5 q19) q30) :);
                                                                                have q53 := (Plot.app q47 (Plot.app (Plot.app q49 (Plot.app q35 q46)) q52) :); have q54 := (Plot.app (@Obj.legal_pi G kx C q19) (Plot.app
                                                                                (Plot.asLegal q10 q19) q29) :); have q56 := (fun (q55 : NSA.Obj.El q19.obj) => q17 (ieval q20 q55) :); have q57 := (@Plot.app _ _ _ _ _ _ _ _ q54 q56
                                                                                (@plot_proof q19 _ q56) :); have q71 := (fun (q58 : Probe) (q59 : NSA.Obj.El (NSA.Arr q58.obj q19.obj)) (q60 : (j : NSA.Obj.El q58.obj) → NSA.Obj.El (q9
                                                                                (ieval q12 (ieval q16 (ieval q20 (ieval q59 j)))))) (q61 : Plot q60) => have q63 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_on G kx C D q58) (fun
                                                                                (q62 : NSA.Obj.El q58.obj) => h) (plot_proof (fun (q62 : NSA.Obj.El q58.obj) => h)) :); have q64 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) X q58 :);
                                                                                have q65 := (Plot.app (@legal_ieval_const q58.obj q19.obj q59 q58) (plot_id q58) :); have q66 := (Plot.app (@legal_ieval_const q19.obj q15.obj q20 q58) q65 :);
                                                                                have q67 := (Plot.app (@legal_ieval_const q15.obj q11.obj q16 q58) q66 :); have q68 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q58) q67 :);
                                                                                have q69 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q58) q68 :); (Plot.app (Plot.app q63 q64) (Plot.app (Plot.asLegal q5 q58) q69) :) :);
                                                                                have q72 := (@plot_fun q19 (fun i => NSA.Obj.El (q9 (ieval q12 (ieval q16 (ieval q20 i))))) (fun i x => HX.Obj C) q23 (Space.prod q6
                                                                                (Space.prod C.zoneSpace C.zoneSpace)) (fun i => instLawElInternalSpaceDyn (q9 (ieval q12 (ieval q16 (ieval q20 i))))) (fun i x =>
                                                                                Obj.instLawProdInternalSpaceDynZoneSpace) (fun i i_1 => on h X (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 i)))))) q71 :); have q73 := (Plot.app
                                                                                (@Plot.app q19 _ _ _ _ _ _ _ (@Hom.legal_preimage G kx C q19) _ (Plot.app (Plot.app q25 q26) (Plot.app q35 q46))) (Plot.app q57 q72) :); have q74 := (Plot.app
                                                                                (@Obj.Iso.legal_hom G kx C q19) (Plot.app (Plot.app q25 q26) (Plot.app q35 q46)) :); have q75 := (Plot.app (@legal_onPi G kx C D q19) (Plot.app
                                                                                (Plot.asLegal q10 q19) q29) :); have q76 := (@Plot.app _ _ _ _ _ _ _ _ q75 (fun (q24 : NSA.Obj.El q19.obj) => h) (plot_proof (fun (q24 : NSA.Obj.El q19.obj) =>
                                                                                h)) :); have q77 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q76 q26) q34 (@plot_proof q19 _ q34) :); have q78 := (@Plot.app _ _ _ _ _ _ _ _ q77 q56
                                                                                (@plot_proof q19 _ q56) :); have q91 : (∀ (q79 : NSA.Obj.El q19.obj) (q80 : Probe), Plot fun (i : NSA.Obj.El q80.obj) (x : NSA.Obj.El (q9 (ieval q12 (ieval q16
                                                                                                              (ieval q20 q79))))) => q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 q79))))) := (fun (q79 : NSA.Obj.El q19.obj) =>
                                                                                let q84 := (ieval q12 (ieval q16 (ieval q20 q79)) :); let q85 := (q9 q84 :); (fun (q80 : Probe) => have q88 := (fun (q81 : Probe) (q82 : NSA.Obj.El
                                                                                (NSA.Arr q81.obj q80.obj)) (q83 : NSA.Obj.El q81.obj → NSA.Obj.El q85) (q86 : Plot q83) => @legal_auto _ _ _ (@instAllLegalWire D) (q4 (ieval q8 q84)) q81 :);
                                                                                (@plot_fun q80 (fun i => NSA.Obj.El q85) (fun i x => Little.Wire D) q23 q6 (fun i => instLawElInternalSpaceDyn q85) (fun i x => instLawWireInternalSpaceDyn)
                                                                                (fun i x => q4 (ieval q8 q84)) q88 :) :) :); have q92 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q78 q46) q91 (@plot_proof q19 _ q91) :); have q93 := (Plot.app q73
                                                                                (Plot.app (Plot.app q74 (Plot.app q57 q72)) q92) :); have q94 := (Plot.app (@Obj.Sub.legal_pi G kx C q19) (Plot.app (Plot.asLegal q10 q19) q29) :);
                                                                                have q95 := (@Plot.app _ _ _ _ _ _ _ _ q94 q56 (@plot_proof q19 _ q56) :); (Plot.app q53 (Plot.app q93 (Plot.app (Plot.app q95 q72) q22)) :) :); (@plot_fun q15
                                                                                (fun i => NSA.Obj.El (q9 (ieval q12 (ieval q16 i))) → Obj.Sub (on h X (q4 (ieval q8 (ieval q12 (ieval q16 i)))))) (fun i x => Obj.Sub (on h X (q4 (ieval q8
                                                                                (ieval q12 (ieval q16 i)))))) (Space.hom q23 C.zoneSpace) C.zoneSpace (fun i => instLawForallHom) (fun i x => Obj.Sub.instLawZoneSpace) (fun i u => Hom.preimage
                                                                                (run h X (diag (q9 (ieval q12 (ieval q16 i))) (q4 (ieval q8 (ieval q12 (ieval q16 i)))))) (Hom.preimage (onPi h X (fun x => q4 (ieval q8 (ieval q12
                                                                                (ieval q16 i)))) q107).hom (Obj.Sub.pi u))) q97 :) :); (@plot_fun q11 (fun i => Scale.Small G (q9 (ieval q12 i))) (fun i x => (NSA.Obj.El (q9
                                                                                (ieval q12 i)) → Obj.Sub (on h X (q4 (ieval q8 (ieval q12 i))))) → Obj.Sub (on h X (q4 (ieval q8 (ieval q12 i))))) (trivialSpace Unit) q110 (fun i =>
                                                                                instLawTrivialSpaceUnit (Scale.Small G (q9 (ieval q12 i)))) (fun i x => instLawForallHom) (fun i [Scale.Small G (q9 (ieval q12 i))] u => Hom.preimage (run h X
                                                                                (diag (q9 (ieval q12 i)) (q4 (ieval q8 (ieval q12 i))))) (Hom.preimage (onPi h X (fun x => q4 (ieval q8 (ieval q12 i))) q107).hom (Obj.Sub.pi u))) q109 :) :);
                                                                                (@plot_fun q7 (fun i => Scale.Small D (q9 i)) (fun i x => [Scale.Small G (q9 i)] → (NSA.Obj.El (q9 i) → Obj.Sub (on h X (q4 (ieval q8 i)))) → Obj.Sub (on h X
                                                                                (q4 (ieval q8 i)))) (trivialSpace Unit) q113 (fun i => instLawTrivialSpaceUnit (Scale.Small D (q9 i))) (fun i x => instLawForallHom) (fun i [Scale.Small D
                                                                                (q9 i)] [Scale.Small G (q9 i)] u => Hom.preimage (run h X (diag (q9 i) (q4 (ieval q8 i)))) (Hom.preimage (onPi h X (fun x => q4 (ieval q8 i)) q107).hom
                                                                                (Obj.Sub.pi u))) q112 :) :); (@plot_fun q2 (fun i => Obj) (fun i x => [Scale.Small D x] → [Scale.Small G x] → (NSA.Obj.El x → Obj.Sub (on h X (q4 i))) → Obj.Sub
                                                                                (on h X (q4 i))) q6 q116 (fun i => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x => instLawForallHom)
                                                                                (fun i {I} [Scale.Small D I] [Scale.Small G I] u => Hom.preimage (run h X (diag I (q4 i))) (Hom.preimage (onPi h X (fun x => q4 i) q107).hom
                                                                                (Obj.Sub.pi u))) q115 :) :); (@plot_fun q1 (fun i => Little.Wire D) (fun i x => {I : Obj} → [Scale.Small D I] → [Scale.Small G I] → (NSA.Obj.El I → Obj.Sub
                                                                                                                (on h X x)) → Obj.Sub (on h X x)) q6 (Space.hom q6 q116) (fun i => instLawWireInternalSpaceDyn) (fun i x => instLawForallHom)
                                                                                                                (fun i {R} {I} [Scale.Small D I] [Scale.Small G I] u => Hom.preimage (run h X (diag I R)) (Hom.preimage (onPi h X (fun x =>
                                                                                                                R) q107).hom (Obj.Sub.pi u))) q118 :))

lemma tight_inter (t : ∀ i, p.Tight (u i)) (hu : Legal u) :
    p.Tight (inter u) :=
  p.tight_preimage _ (p.tight_pi (by exact fun I_1 => plot_fun fun J r x a => legal_auto R J) hu t)

lemma mem_inter (a : (on h X R).El ⊤) (hu : Legal u) :
    a ∈ₕ inter u ↔ ∀ i, a ∈ₕ u i := by
  rw [inter,Hom.mem_preimage,Hom.mem_preimage,Obj.Sub.mem_pi (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto (on h X R) J) (hU := by exact fun I => hu I)]
  apply forall_congr'; intro i
  rw [←run_eval, ←Hom.comp_apply,←run_comp,diag,eval_tuple,run_id,Hom.id_apply]
  exacts [fun I_1 => plot_fun fun J r x a => legal_auto R J, fun I_1 => plot_fun fun J r x a => legal_auto (Little.id R) J]
end

variable (l : Line R)

/-- Solution cut on variables indexed by line. -/
def sol (g : File p) : (on h X R).Sub :=
  haveI := rows_small g.prop.1
  haveI := (rows_small g.prop.1).mono h
  inter fun i => test l ⟨rowList g.val i, g.prop.2 _ (row_mem ..)⟩

set_option maxRecDepth 100000 in
lemma legal_sol : Legal (@sol D G kx C h X p) := by unfold sol; (set_option backward.isDefEq.respectTransparency false in
                                                                          let q6 := internalSpace Dyn
                                                                          let q15 := claims letters
                                                                          let q16 := fun g => Budget.Ok (budget p) g
                                                                          have q23 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type 1)))
                                                                          let q24 := Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q15
                                                                          have q68 := fun (q65 : File p) (q66 : NSA.Obj.El (Rows q65.val)) => And.right (@Subtype.prop (Guard letters) q16 q65) _ (@row_mem q15 q65.val q66)
                                                                          have q73 := fun (q71 : File p) => rows_small (@And.left _ _ (@Subtype.prop _ q16 q71))
                                                                          have q76 := fun (q74 : File p) => have q75 := (rows_small (@And.left _ _ (@Subtype.prop _ q16 q74)) :); (Small.mono q75 h :)
                                                                          exact fun (q1 : Probe) => have q80 := (fun (q2 : Probe) (q3 : NSA.Obj.El (NSA.Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Little.Wire D) (q5 : Plot q4) =>
                                                                            have q78 := (fun (q7 : Probe) (q8 : NSA.Obj.El (NSA.Arr q7.obj q2.obj)) (q9 : (j : NSA.Obj.El q7.obj) → Line (q4 (ieval q8 j))) (q10 : Plot q9) => have q70 := (fun
                                                                            (q11 : Probe) (q12 : NSA.Obj.El (NSA.Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → File p) (q14 : Plot q13) => have q17 := (Plot.app
                                                                            (@legal_ieval_const q11.obj q7.obj q12 q11) (plot_id q11) :); have q18 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q11) q17 :); have q19 := (Plot.app
                                                                            (@legal_inter _ _ kx C h X q11) (Plot.app (Plot.asLegal q5 q11) q18) :); have q20 := (@legal_auto _ _ _ (instAllLegalEl (fixed
                                                                            (Option Unit))) Transfer.Prog.empty q11 :); have q22 := (fun (q21 : NSA.Obj.El q11.obj) => @HFinset.card._proof_1 q15 ((q13 q21).val) :);
                                                                            have q25 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q23 q24 q11) (plot_val q14) :); have q26 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                                            ℕ) _ _ (fun i => HFinset.card (q13 i).val) q20 (@Transfer.Prog.plot_read _ _ _ _ _ _ q22 q25) :); have q27 := (Transfer.Prog.plot_readType _ (fun ρ =>
                                                                            Fin ρ.2) q26 :); have q28 := (@Plot.app _ _ _ _ _ _ _ _ q19 (fun i => Rows (q13 i).val) q27 :); have q31 := (fun (q29 : NSA.Obj.El q11.obj) => have q30 := (And.left
                                                                            (@Subtype.prop (Guard letters) q16 (q13 q29)) :); (rows_small q30 :) :); have q32 := (@Plot.app _ _ _ _ _ _ _ _ q28 q31 (plot_proof q31) :); have q35 := (fun
                                                                            (q33 : NSA.Obj.El q11.obj) => have q34 := (And.left (@Subtype.prop (Guard letters) q16 (q13 q33)) :); (Small.mono (rows_small q34) h :) :);
                                                                            have q36 := (@Plot.app _ _ _ _ _ _ _ _ q32 q35 (plot_proof q35) :); have q64 := (fun (q37 : Probe) (q38 : NSA.Obj.El (NSA.Arr q37.obj q11.obj))
                                                                            (q39 : (j : NSA.Obj.El q37.obj) → NSA.Obj.El (Rows (q13 (ieval q38 j)).val)) (q40 : Plot q39) => have q41 := (Plot.app (@legal_ieval_const q37.obj q11.obj q38 q37)
                                                                            (plot_id q37) :); have q42 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q37) q41 :); have q43 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q37) q42 :);
                                                                            have q44 := (Plot.app (@legal_test _ _ kx C h X p q37) (Plot.app (Plot.asLegal q5 q37) q43) :); have q45 := (Plot.app q44 (Plot.app (Plot.asLegal q10 q37) q42) :);
                                                                            have q49 := (fun (q46 : NSA.Obj.El q37.obj) => have q47 := (@Subtype.prop (Guard letters) q16 (q13 (ieval q38 q46)) :); have q48 := (@row_mem q15 ((q13
                                                                            (ieval q38 q46)).val) (q39 q46) :); (And.right q47 _ q48 :) :); have q50 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q37 :);
                                                                            have q53 := (fun (q51 : NSA.Obj.El q37.obj) => @HFinset.card._proof_1 q15 ((q13 (ieval q38 q51)).val) :); have q54 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                            Finset ρ.2) (@legal_auto _ _ _ q23 q24 q37) (plot_val (Plot.app (Plot.asLegal q14 q37) q41)) :); have q55 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _
                                                                            (fun i => HFinset.card (q13 (ieval q38 i)).val) q50 (@Transfer.Prog.plot_read _ _ _ _ _ _ q53 q54) :); have q56 := (Transfer.Prog.plot_readType _ (fun ρ =>
                                                                            Fin ρ.2) q55 :); have q57 := (@Plot.app _ _ _ _ _ _ _ _ (legal_ieval q37) (fun i => Rows (q13 (ieval q38 i)).val) q56 :); have q58 := (@legal_auto _ _ _
                                                                            (instAllLegalEl (GermKit.U.standard (Type 1))) q15 q37 :); have q61 := (fun (q59 : NSA.Obj.El q37.obj) => @rowList._proof_1 q15 ((q13 (ieval q38 q59)).val) :);
                                                                            have q62 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q57 q58) (fun i => rowList (q13 (ieval q38 i)).val) (@Transfer.Prog.plot_read _ _ _ _ _ _ q61 q54) :);
                                                                            have q63 := (@plot_subtype_mk _ _ _ _ _ _ q49 (Plot.app q62 q40) :); (Plot.app q45 q63 :) :); have q69 := (@plot_fun q11 (fun i => NSA.Obj.El (Rows (q13 i).val))
                                                                            (fun i x => Obj.Sub (on h X (q4 (ieval q8 (ieval q12 i))))) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn (Rows (q13 i).val)) (fun i x =>
                                                                            Obj.Sub.instLawZoneSpace) (fun i i_1 => test (q9 (ieval q12 i)) ⟨ieval (rowList (q13 i).val) i_1, q68 (q13 i) i_1⟩) q64 :); (Plot.app q36 q69 :) :); (@plot_fun q7
                                                                            (fun i => File p) (fun i x => Obj.Sub (on h X (q4 (ieval q8 i)))) q6 C.zoneSpace (fun i => instLawSubtype q16) (fun i x => Obj.Sub.instLawZoneSpace) (fun
                                                                            (i : NSA.Obj.El q7.obj) => fun (g : File p) => @inter D G kx C h X (q4 (ieval q8 i)) (Rows g.val) (q73 g) (q76 g) (fun i_1 => test (q9 i) ⟨ieval
                                                                            (rowList g.val) i_1, q68 g i_1⟩)) q70 :) :); (@plot_fun q2 (fun i => Line (q4 i)) (fun i x => File p → Obj.Sub (on h X (q4 i))) q6 (Space.hom q6 C.zoneSpace)
                                                                            (fun i => instLawElInternalSpaceDyn (NSA.Arr (q4 i).ix (keys letters))) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q2.obj) => fun (l : Line (q4 i)) => fun
                                                                            (g : File p) => @inter D G kx C h X (q4 i) (Rows g.val) (q73 g) (q76 g) (fun i_1 => test l ⟨ieval (rowList g.val) i_1, q68 g i_1⟩)) q78 :) :);
                                                                            (@plot_fun q1 (fun i => Little.Wire D) (fun i x => Line x → File p → Obj.Sub (on h X x)) q6 (Space.hom q6 (Space.hom q6 C.zoneSpace)) (fun i =>
                                                                               instLawWireInternalSpaceDyn) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q1.obj) => fun {R : Little.Wire D} => fun (l : Line R) => fun (g : File p) =>
                                                                               @inter D G kx C h X R (Rows g.val) (q73 g) (q76 g) (fun i => test l ⟨ieval (rowList g.val) i, q68 g i⟩)) q80 :))

lemma tight_sol (g : File p) : p.Tight (sol l g) := by
  have := rows_small g.prop.1
  have := (rows_small g.prop.1).mono h
  unfold sol; exact tight_inter (hu := by (set_option backward.isDefEq.respectTransparency false in
                                           let q5 := Rows g.val
                                           have q10 := @Subtype.prop (Guard letters) (fun g => Budget.Ok (budget p) g) g
                                           have q18 := fun (q16 : NSA.Obj.El q5) => And.right q10 _ (@row_mem (claims letters) g.val q16)
                                           exact fun (q1 : Probe) => have q15 := (fun (q2 : Probe) (q3 : NSA.Obj.El (NSA.Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q5) (q6 : Plot q4) => have q7 := (Plot.app
                                             (@legal_test _ _ kx C h X p q2) (@legal_auto _ _ _ (@instAllLegalWire D) R q2) :); have q8 := (@legal_auto _ _ _ (instAllLegalEl (NSA.Arr R.ix (keys letters))) l q2 :); have q12 := (fun
                                             (q9 : NSA.Obj.El q2.obj) => And.right q10 _ (@row_mem (claims letters) g.val (q4 q9)) :); have q13 := (@legal_ieval_const q5 (claims letters) (rowList g.val) q2 :);
                                             have q14 := (@plot_subtype_mk _ _ _ _ _ _ q12 (Plot.app q13 q6) :); (Plot.app (Plot.app q7 q8) q14 :) :);
                                             (@plot_fun q1 (fun i => NSA.Obj.El q5) (fun i x => Obj.Sub (on h X R)) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn q5) (fun i x => Obj.Sub.instLawZoneSpace) (fun i i_1 =>
                                                test l ⟨ieval (rowList g.val) i_1, q18 i_1⟩) q15 :))) _ (fun i => tight_test ..)

lemma mem_sol {g : File p} {a : (on h X R).El ⊤} :
    a ∈ₕ sol l g ↔ ∀ c : Safe p, c.val ∈ g.val → a ∈ₕ test l c := by
  have := rows_small g.prop.1
  have := (rows_small g.prop.1).mono h
  rw [sol,mem_inter] <;> try (set_option backward.isDefEq.respectTransparency false in
                              let q5 := Rows g.val
                              have q10 := @Subtype.prop (Guard letters) (fun g => Budget.Ok (budget p) g) g
                              have q18 := fun (q16 : NSA.Obj.El q5) => And.right q10 _ (@row_mem (claims letters) g.val q16)
                              exact fun (q1 : Probe) => have q15 := (fun (q2 : Probe) (q3 : NSA.Obj.El (NSA.Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q5) (q6 : Plot q4) => have q7 := (Plot.app (@legal_test _ _ kx C h X p q2)
                                (@legal_auto _ _ _ (@instAllLegalWire D) R q2) :); have q8 := (@legal_auto _ _ _ (instAllLegalEl (NSA.Arr R.ix (keys letters))) l q2 :); have q12 := (fun (q9 : NSA.Obj.El q2.obj) => And.right q10 _ (@row_mem
                                (claims letters) g.val (q4 q9)) :); have q13 := (@legal_ieval_const q5 (claims letters) (rowList g.val) q2 :); have q14 := (@plot_subtype_mk _ _ _ _ _ _ q12 (Plot.app q13 q6) :); (Plot.app
                                (Plot.app q7 q8) q14 :) :); (@plot_fun q1 (fun i => NSA.Obj.El q5) (fun i x => Obj.Sub (on h X R)) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn q5) (fun i x => Obj.Sub.instLawZoneSpace)
                                                               (fun i i_1 => test l ⟨ieval (rowList g.val) i_1, q18 i_1⟩) q15 :))
  constructor
  · rintro h ⟨c,_⟩ m
    obtain ⟨i,e⟩ := row_onto m
    change _ = c at e; subst c
    exact h i
  · exact fun h i => h _ (row_mem ..)

def nullFile (p : Plate h X) : File p := ⟨⊥,(budget p).ok_bot⟩

/-- Union of guards. -/
def merge (g k : File p) : File p := ⟨_,g.prop.sup k.prop⟩

/-- Singleton constraint. -/
def unit (c : Safe p) : File p := ⟨_,((budget p).ok_only _).mpr c.prop⟩

lemma sol_anti {g k : File p} (e : g ≤ k) : sol l k ≤ sol l g := by
  rw [Obj.Sub.le_iff]
  intro x hx
  rw [mem_sol] at hx ⊢
  exact fun c h => hx c (e h)

lemma sol_null : sol l (nullFile p) = ⊤ := by
  ext; simp [mem_sol,nullFile]

lemma sol_merge (g k : File p) : sol l (merge g k) = sol l g ⊓ sol l k := by
  ext; simp [mem_sol,merge,or_imp,forall_and]

lemma sol_unit (c : Safe p) : sol l (unit c) = test l c := by
  ext; simp [mem_sol,unit,Subtype.val_inj]

lemma mem_test (a : (on h X R).El ⊤) (c : Safe p)
    (x : Sigil p A) {r : Sensor (port A)} {d}
    (e : see r d x.val = c.val) :
    a ∈ₕ test l c ↔ scan l x a ∈ₕ body p A r := by
  rw [test_eq _ _ _ e,Hom.mem_preimage]

lemma seen {a : (on h X R).El ⊤} {g : File p}
    (x : Sigil p A) {r : Sensor (port A)} {d}
    (s : see r d x.val ∈ g.val) (ha : a ∈ₕ sol l g) :
    scan l x a ∈ₕ body p A r :=
  (mem_test l a ⟨_,g.prop.2 _ s⟩ x rfl).mp ((mem_sol l).mp ha _ s)

lemma sol_pre (m : Line T) (g : File p) (f : on h X T ⟶ₕ on h X R)
    (nat : ∀ c : Safe p, c.val ∈ g.val → scan m (parse c) = (scan l (parse c)).comp f) :
    sol m g = f.preimage (sol l g) := by
  ext
  rw [Hom.mem_preimage,mem_sol,mem_sol]
  apply forall_congr'; intro c
  apply imp_congr_right; intro s
  rw [test,test,nat c s,Hom.mem_preimage,Hom.mem_preimage,Hom.comp_apply]

end OAI.NumberTheory.EllipticRank.PlateBuild
