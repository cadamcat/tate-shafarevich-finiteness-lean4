-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Dense.Fold
public import OAI.NumberTheory.EllipticRank.Dense.Interval

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ} {s : Obs G}
variable {X Y Z : C.Obj} {I J : NSA.Obj.{0}} [G.Small I] [G.Small J]

namespace Dense.Runner
open NSA.Dense Growth

/-- Stores one array for each of a series of shapes. -/
abbrev Stack := ℕ → Sheet

def layer (F : Hy Stack) (i : ℕˢ) : Hy Sheet := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Stack) × ℕ) (fun ρ => Sheet) (fun ρ => (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stack) (fun ρ => ℕ) (fixed ℕ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stack) (fixed Stack) Transfer.Prog.empty F) i) (fixed Sheet) (by
                                                    (set_option backward.isDefEq.respectTransparency false in
                                                     have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → Stack) (q3 : Rep q1 F q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Stack)
                                                       (fixed Stack) _ F _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 i q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                       (fixed ℕ) _ i _ q4 q6 q5 :); have q8 := (Transfer.Prog.fits _ (fun ρ => Sheet) (fun ρ => ρ.1.2 ρ.2) _ (fixed Sheet) _ q7 (@Transfer.tr_std q1 Type Sheet) :);
                                                       (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stack) q11 :)
                                                     exact Transfer.doneClose _ _ q13))
def opp (n i : ℕˢ) : ℕˢ := n - 1 - i
lemma opp_mod {n : ℕˢ} (hn : G.Mod n) (i : ℕˢ) : G.Mod (opp n i) := by
  have h : (opp n i : ℝˢ) ≤ n := by (suffices q0 : ∀ {n : ℕ} (i : ℕ), LE.le (α := ℝ) (Nat.cast (n - OfNat.ofNat (nat_lit 1) - i)) (Nat.cast n) from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                          (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q6 (@Transfer.tr_std q1 ℕ 1) :);
                                          have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat n 1) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n - 1) _ (fun i => q2 i - 1)
                                          (@Transfer.Prog.models_empty q1) q8 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q6 :); have q21 := (fun (q4 : ShelfModel.Sample → ℕ)
                                          (q5 : Rep q1 i q4) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q4 q9 q5 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat
                                          (n - 1) i) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (opp n i) _ (fun i => q2 i - 1 - q4 i) (@Transfer.Prog.models_empty q1) q11 :);
                                          have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (opp n i)) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (opp n i)) _
                                          (fun i => Nat.cast (q2 i - 1 - q4 i)) (@Transfer.Prog.models_empty q1) q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 i)) q14 q15 :);
                                          have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :); have q19 := (fun (q18 : ShelfModel.Sample) => @q0 (q2 q18) (q4 q18) :); (Transfer.doneBase q1 _
                                          (Transfer.finish _ _ q17 q19) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
                                        exact Transfer.doneClose _ _ q25); clear n hn i; intro n i); norm_cast; omega
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (opp n i)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   let q10 := Tropic.Op.sub q5 q2 (hnatCast n)
   let q11 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => q10) }
   have q12 := Tropic.spot_intro q5 q11 2 (hnatCast n) 7 rfl rfl
   have q13 := @Iff.mp _ (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 q2 (hnatCast n)) h
   have q14 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q11 3 q10 7 rfl rfl) q13
   have q25 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q27 := fun (q1 : ¬Scale.Mod G q2) => have q19 := (fun (q17 : Tropic.Good q5 true true q2) => have q18 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (opp n i)) q17 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1 q18 :) :);
     have q21 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (hnatCast n)) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q9) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 3))) q14 :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _
     (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q15 :); (Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 3))))) q16 0 (@Tropic.checked q5 q11 _ 7 rfl rfl) q19 :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :);
     have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) hn q22 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) _ _ q12
     (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) _ _
     (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q23 _ q24) q25 :); (Tropic.Mag.finish _ _ q26 :)
   exact Classical.byContradiction q27)

variable (R : Runner X Y) {n k d : ℕˢ}

/-- Score for shape i × (n-1-i). -/
def entry (d : ℕˢ) (hn : G.Mod n) (F : Hy Stack) (i : HFin n) : G.R :=
  R.score d (hval i) (opp n (hval i)) (mod_val i hn) (opp_mod hn _) (layer F (hval i))

/-- Total score over shapes. -/
def total (d n : ℕˢ) (hn : G.Mod n) (F : Hy Stack) : G.R :=
  have := Scale.small_hFin hn
  Scale.sum (R.entry d hn F)

lemma legal_entry : Legal (@entry G _ _ X Y R) := by unfold entry; (set_option backward.isDefEq.respectTransparency false in
                                                                             let q6 := internalSpace Dyn
                                                                             have q72 := @mod_val G
                                                                             have q76 := fun {q73 : NSA.Obj.El (fixed ℕ)} (q74 : Scale.Mod G (hnatCast q73)) (q75 : NSA.Obj.El (HFin q73)) => opp_mod q74 (hval q75)
                                                                             let q79 := Space.hom q6 (Space.witness q6)
                                                                             let q82 := Space.hom q6 q79
                                                                             let q85 := Space.hom (trivialSpace Unit) q82
                                                                             exact fun (q1 : Probe) => have q87 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (fixed ℕ)) (q5 : Plot q4) =>
                                                                               have q84 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El (fixed ℕ)) (q10 : Plot q9) => have q81 := (fun
                                                                               (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj)) (q13 : ∀ (j : NSA.Obj.El q11.obj), Scale.Mod G (hnatCast (q4 (ieval q8 (ieval q12 j)))))
                                                                               (q14 : Plot q13) => have q78 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q11.obj)) (q17 : NSA.Obj.El q15.obj → Hy Stack) (q18 : Plot q17) =>
                                                                               have q71 := (fun (q19 : Probe) (q20 : NSA.Obj.El (Arr q19.obj q15.obj)) (q21 : (j : NSA.Obj.El q19.obj) → NSA.Obj.El (HFin (q4 (ieval q8 (ieval q12 (ieval q16
                                                                               (ieval q20 j))))))) (q22 : Plot q21) => have q23 := (Plot.app (@legal_ieval_const q19.obj q15.obj q20 q19) (plot_id q19) :); have q24 := (Plot.app
                                                                               (@legal_ieval_const q15.obj q11.obj q16 q19) q23 :); have q25 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q19) q24 :); have q26 := (Plot.app
                                                                               (@legal_score G κ C X Y R q19) (Plot.app (Plot.asLegal q10 q19) q25) :); have q29 := (fun (q27 : NSA.Obj.El q19.obj) => @hval._proof_1 (q4 (ieval q8 (ieval q12
                                                                               (ieval q16 (ieval q20 q27))))) (q21 q27) :); have q30 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q19 :);
                                                                               have q31 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q19) q25 :); have q32 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) q30 (Plot.app
                                                                               (Plot.asLegal q5 q19) q31) :); have q33 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q32 q22 :); have q34 := (@Plot.app _ _ _ _ _ _ _ _ q26 (fun i => hval
                                                                               (q21 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q29 q33) :); have q37 := (fun (q35 : NSA.Obj.El q19.obj) => @instSubHy._proof_1 ℕ instSubNat (q4 (ieval q8
                                                                               (ieval q12 (ieval q16 (ieval q20 q35)))) - 1) (hval (q21 q35)) :); have q40 := (fun (q38 : NSA.Obj.El q19.obj) => @instSubHy._proof_1 ℕ instSubNat (q4 (ieval q8
                                                                               (ieval q12 (ieval q16 (ieval q20 q38))))) 1 :); have q41 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q19 :);
                                                                               have q42 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q40 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q32 q41) :); have q43 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                                               ℕ) _ _ (fun i => hval (q21 i)) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q30 q42) (@Transfer.Prog.plot_read _ _ _ _ _ _ q29 q33) :);
                                                                               have q44 := (@Plot.app _ _ _ _ _ _ _ _ q34 (fun i => opp (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 i))))) (hval (q21 i)))
                                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q37 q43) :); have q47 := (fun (q45 : NSA.Obj.El q19.obj) => mod_val (q21 q45) (q13 (ieval q16 (ieval q20 q45))) :);
                                                                               have q48 := (@Plot.app _ _ _ _ _ _ _ _ q44 q47 (plot_proof q47) :); have q51 := (fun (q49 : NSA.Obj.El q19.obj) => opp_mod (q13 (ieval q16 (ieval q20 q49)))
                                                                               (hval (q21 q49)) :); have q52 := (@Plot.app _ _ _ _ _ _ _ _ q48 q51 (@plot_proof q19 _ q51) :); have q67 := (fun (q53 : NSA.Obj.El q19.obj) => have q66 := (fun
                                                                               (q54 : ShelfModel.Stage) => have q64 := (fun (q55 : ShelfModel.Sample → Stack) (q56 : Rep q54 (q17 (ieval q20 q53)) q55) =>
                                                                               have q59 := (Transfer.Prog.models_push _ (fun ρ => Stack) (fixed Stack) _ (q17 (ieval q20 q53)) _ q55 (@Transfer.Prog.models_empty q54) q56 :); have q62 := (fun
                                                                               (q57 : ShelfModel.Sample → ℕ) (q58 : Rep q54 (hval (q21 q53)) q57) => have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval
                                                                               (q21 q53)) _ q57 q59 q58 :); have q61 := (Transfer.Prog.fits _ (fun ρ => Sheet) (fun ρ => ρ.1.2 ρ.2) _ (fixed Sheet) _ q60 (@Transfer.tr_std q54 Type Sheet) :);
                                                                               (Transfer.doneBase q54 _ q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q54 Type ℕ) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                               (@Transfer.tr_std q54 Type Stack) q64 :) :); (Transfer.doneClose _ _ q66 :) :); have q68 := (Transfer.Prog.plot_push _ (fun ρ => Stack) q30 (Plot.app
                                                                               (Plot.asLegal q18 q19) q23) :); have q69 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q21 i)) q68
                                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q29 q33) :); (@Plot.app _ _ _ _ _ _ _ _ q52 (fun i => layer (q17 (ieval q20 i)) (hval (q21 i)))
                                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q67 q69) :) :); (@plot_fun q15 (fun i => NSA.Obj.El (HFin (q4 (ieval q8 (ieval q12 (ieval q16 i)))))) (fun i x =>
                                                                               Scale.R G) q6 (Space.witness q6) (fun i => instLawElInternalSpaceDyn (HFin (q4 (ieval q8 (ieval q12 (ieval q16 i)))))) (fun i x =>
                                                                               Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => score R (q9 (ieval q12 (ieval q16 i))) (hval i_1) (opp (q4 (ieval q8 (ieval q12 (ieval q16 i))))
                                                                               (hval i_1)) (q72 i_1 (q13 (ieval q16 i))) (q76 (q13 (ieval q16 i)) i_1) (layer (q17 i) (hval i_1))) q71 :) :); (@plot_fun q11 (fun i => Hy Stack) (fun i x =>
                                                                               NSA.Obj.El (HFin (q4 (ieval q8 (ieval q12 i)))) → Scale.R G) q6 q79 (fun i => instLawElInternalSpaceDyn (fixed Stack)) (fun i x => instLawForallHom)
                                                                               (fun i F i_1 => score R (q9 (ieval q12 i)) (hval i_1) (opp (q4 (ieval q8 (ieval q12 i))) (hval i_1)) (q72 i_1 (q13 i)) (q76 (q13 i) i_1) (layer F
                                                                               (hval i_1))) q78 :) :); (@plot_fun q7 (fun i => Scale.Mod G (hnatCast (q4 (ieval q8 i)))) (fun i x => Hy Stack → NSA.Obj.El (HFin (q4 (ieval q8 i))) → Scale.R G)
                                                                               (trivialSpace Unit) q82 (fun i => instLawTrivialSpaceUnit (Scale.Mod G (hnatCast (q4 (ieval q8 i))))) (fun i x => instLawForallHom) (fun i hn F i_1 => score R
                                                                               (q9 i) (hval i_1) (opp (q4 (ieval q8 i)) (hval i_1)) (q72 i_1 hn) (q76 hn i_1) (layer F (hval i_1))) q81 :) :); (@plot_fun q2 (fun i => NSA.Obj.El (fixed ℕ))
                                                                               (fun i x => Scale.Mod G (hnatCast (q4 i)) → Hy Stack → NSA.Obj.El (HFin (q4 i)) → Scale.R G) q6 q85 (fun i => instLawElInternalSpaceDyn (fixed ℕ)) (fun i x =>
                                                                               instLawForallHom) (fun i d hn F i_1 => score R d (hval i_1) (opp (q4 i) (hval i_1)) (q72 i_1 hn) (q76 hn i_1) (layer F (hval i_1))) q84 :) :);
                                                                               (@plot_fun q1 (fun i => NSA.Obj.El (fixed ℕ)) (fun i x => NSA.Obj.El (fixed ℕ) → Scale.Mod G (hnatCast x) → Hy Stack → NSA.Obj.El (HFin x) → Scale.R G) q6
                                                                                  (Space.hom q6 q85) (fun i => instLawElInternalSpaceDyn (fixed ℕ)) (fun i x => instLawForallHom) (fun i {n} d hn F i_1 => score R d (hval i_1) (opp n
                                                                                  (hval i_1)) (q72 i_1 hn) (q76 hn i_1) (layer F (hval i_1))) q87 :))
lemma legal_total : Legal R.total := by unfold total; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Scale.legal_sum J_3)
                                          (Transfer.Prog.plot_readType ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3)
                                          (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (plot_proof fun i => Scale.small_hFin (x_2 (ieval r_2 i)))) (Plot.app (Plot.app (Plot.app (Plot.app
  (legal_entry R J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun i => x_2 (ieval r_2 i))) ‹Plot x_3›)

variable {R}

/-- Peel bit to double `n`; use each input shape twice. -/
def twice (F : Hy Stack) : Hy Stack :=
  Transfer.Prog.read ((_ : PUnit.{1}) × Stack) (fun ρ => ℕ → Sheet) (fun ρ i => unfoldBit ((delta% ρ.2) (i / 2))) (Transfer.Prog.push PUnit.{1} (fun ρ => Stack) (fixed Stack) Transfer.Prog.empty F) (fixed Stack) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stack) (q3 : Rep q1 F q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stack) (fixed Stack) _ F _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ → Sheet) (fun ρ i => unfoldBit (ρ.2 (i / 2))) _ (fixed Stack) _ q4 (@Transfer.tr_std q1 Type Stack) :); (Transfer.doneBase q1 _ q5 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stack) q6 :)
       exact Transfer.doneClose _ _ q8))

lemma two_mod (hn : G.Mod n) : G.Mod (↑(n*2 : ℕˢ)) := by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                     let q3 : (Hy ℝ) := hnatCast n * 2
                                                                     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                     let q7 := Tropic.Step.one q6
                                                                     have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                                                     have q11 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul q6 (hnatCast n) 2 q3 rfl) (Tropic.Op.castRow q6 2)
                                                                     have q12 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast n) }) 1 q3 7 rfl rfl
                                                                     have q13 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast n) }) 2 (hnatCast n) 7 rfl rfl
                                                                     have q14 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q12 _ _ q13 _ _ q11)
                                                                     have q20 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast n) }) 0 q7 7 rfl rfl
                                                                     have q23 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast n) }) (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 7 1)))))) 7 rfl rfl
                                                                     have q25 := fun (q1 : ¬Scale.Mod G q3) => have q18 := (fun (q10 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q3 (hnatCast n)) => have q15 := (Tropic.Lin.times _ _ _ _
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q13 q10) 2 :); have q16 := (Tropic.Lin.plus _ _ _ _ _
                                                                       (Tropic.Lin.ofZero _ _ false q3 _ q14) _ q15 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) _ q16 0 (@Tropic.checked q6 _ _ 7 rfl rfl)
                                                                       (Tropic.Step.cmp_z q6 (Scale.v G) q3 q7 q1) :) :); have q19 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) (Tropic.Step.cmp_z q6
                                                                       (Scale.v G) q3 q7 q1) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q20 hn q19 (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q22 := (Tropic.Mag.plus _ _ _ _ q21 _
                                                                       (@Tropic.Mag.weak q6 _ _ _ q3 _ q12 _ _ q13 (Classical.byContradiction q18) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q7 q1) (@Tropic.Mag.twoMark q6 _)) :);
                                                                       have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ q12 q1 q9 _ q22 q23 :); (Tropic.Mag.finish _ _ q24 :)
                                                                     exact Classical.byContradiction q25)

/-- Peeling at least quadruples total. -/
lemma total_twice (h : R.Rules k) (hd : d < k) (hn : G.Mod n) (F : Hy Stack) :
    4 * R.total (d+1) n hn F ≤ R.total d (n*2) (two_mod hn) (twice F) := by
  have := Scale.small_hFin hn
  have := Scale.small_hFin (two_mod hn)
  have step (i : HFin n) (j : HFin (n*2)) (he : hval j / 2 = hval i) :
      2 * R.entry (d+1) hn F i ≤ R.entry d (two_mod hn) (twice F) j := by
    have t : layer (twice F) (hval j) = expandSheet (layer F (hval i)) := by
      rw [← he]; (suffices q0 : ∀ (F : Stack) {n : ℕ} (j : Fin (n * Nat.cast (nat_lit 2))), (fun (i : ℕ) => unfoldBit (F (i / OfNat.ofNat (nat_lit 2)))) j.val = unfoldBit (F (j.val / Nat.cast (nat_lit 2))) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     let q4 := fixed Stack
                     have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     let q11 := n * 2
                     have q29 := fun (q17 : ShelfModel.Stage) => have q27 := (fun (q18 : ShelfModel.Sample → Stack) (q19 : Rep q17 (twice F) q18) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Stack) q4 _ (twice F) _ q18
                       (@Transfer.Prog.models_empty q17) q19 :); have q25 := (fun (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q17 (hval j) q20) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ q20 q22 q21 :);
                       have q24 := (Transfer.Prog.fits _ (fun ρ => Sheet) (fun ρ => ρ.1.2 ρ.2) _ (fixed Sheet) _ q23 (@Transfer.tr_std q17 Type Sheet) :); (Transfer.doneBase q17 _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _
                       (@Transfer.tr_std q17 Type ℕ) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type Stack) q27 :)
                     have q37 := fun (q30 : ShelfModel.Stage) => have q35 := (fun (q31 : ShelfModel.Sample → Stack) (q32 : Rep q30 F q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Stack) q4 _ F _ q31
                       (@Transfer.Prog.models_empty q30) q32 :); have q34 := (Transfer.Prog.fits _ (fun ρ => ℕ → Sheet) (fun ρ i => unfoldBit (ρ.2 (i / 2))) _ q4 _ q33 (@Transfer.tr_std q30 Type Stack) :);
                       (Transfer.doneBase q30 _ q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 Type Stack) q35 :)
                     let q49 := hval j / 2
                     let q50 := layer F q49
                     have q63 := fun (q51 : ShelfModel.Stage) => have q61 := (fun (q52 : ShelfModel.Sample → Stack) (q53 : Rep q51 F q52) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Stack) q4 _ F _ q52
                       (@Transfer.Prog.models_empty q51) q53 :); have q59 := (fun (q54 : ShelfModel.Sample → ℕ) (q55 : Rep q51 q49 q54) => have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q49 _ q54 q56 q55 :);
                       have q58 := (Transfer.Prog.fits _ (fun ρ => Sheet) (fun ρ => ρ.1.2 ρ.2) _ (fixed Sheet) _ q57 (@Transfer.tr_std q51 Type Sheet) :); (Transfer.doneBase q51 _ q58 :) :); (Transfer.dischargeFixed _ _ _ _ _
                       (@Transfer.tr_std q51 Type ℕ) q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 Type Stack) q61 :)
                     have q79 := fun (q1 : ShelfModel.Stage) => have q77 := (fun (q2 : ShelfModel.Sample → Stack) (q3 : Rep q1 F q2) => have q75 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 n q5) =>
                       have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q8
                       (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n 2) _ q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i =>
                       q5 i * Nat.cast 2) (@Transfer.Prog.models_empty q1) q10 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q74 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → Fin (q5
                       (q14.run i) * Nat.cast 2)) (q16 : Rep q14.stage j q15) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Stack) q4 _ F _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :);
                       have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q37) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Stack) q4 _ (twice F) _ (fun i i_1 => unfoldBit (q2 (q14.run i) (i_1 / 2)))
                       (@Transfer.Prog.models_empty q14.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q5 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q6 q14) :);
                       have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q41 (@Transfer.tr_std q14.stage ℕ (Nat.cast 2)) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _
                       (@instMulHy._proof_1 ℕ instMulNat n 2) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => q5 (q14.run i) * Nat.cast 2) (@Transfer.Prog.models_empty q14.stage) q43 :);
                       have q45 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q11) _ j _ q15 q44 q16 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q11 j) _ q45 :); have q47 := (Transfer.Prog.models_push _
                       (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q15 i).val) q40 q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q29) _ q47 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _
                       (@instDivHy._proof_1 ℕ Nat.instDiv (hval j) 2) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q14.stage) q46)
                       (@Transfer.tr_std q14.stage ℕ (Nat.cast 2))) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q49 _ (fun i => (q15 i).val / Nat.cast 2) q38 q64 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _
                       (Transfer.doneClose _ _ q63) _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Sheet) (fixed Sheet) _ q50 _ (fun i => q2 (q14.run i) ((q15 i).val / Nat.cast 2))
                       (@Transfer.Prog.models_empty q14.stage) q66 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (expandSheet._proof_1 q50) _ q67 :); have q69 := (Transfer.tr_eq _ _ (layer (twice F) (hval j))
                       (expandSheet q50) _ _ q48 q68 :); have q72 := (fun (q70 : ShelfModel.Sample) => @q0 (q2 (q14.run q70)) (q5 (q14.run q70)) (q15 q70) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q69 q72) :) :);
                       (Transfer.discharge _ _ (HFin q11) _ _ q13 q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stack) q77 :)
                     exact Transfer.doneClose _ _ q79); rename_i qc0; clear n total_twice hn F qc0 this i j he; intro F n j); rfl
    unfold entry
    rw [t]
    exact score_double h hd _ _ _ _
      (by (suffices q0 : ∀ {n : ℕ} (j : Fin (n * Nat.cast (nat_lit 2))) (i : Fin n), j.val / Nat.cast (nat_lit 2) = i.val → Nat.cast (nat_lit 2) * i.val ≤ j.val from (by
              set_option backward.isDefEq.respectTransparency false in
              have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
              let q8 := n * 2
              have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q5 (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _
                (@instMulHy._proof_1 ℕ instMulNat n 2) _ q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => q2 i * Nat.cast 2) (@Transfer.Prog.models_empty q1) q7 :);
                have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q48 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Fin (q2 (q11.run i) * Nat.cast 2)) (q13 : Rep q11.stage j q12) =>
                have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
                Fin ρ.2) _ _ q14 :); have q47 := (fun (q16 : Reidx q11.stage) (q17 : (i : ShelfModel.Sample) → Fin (q2 (q11.run (q16.run i)))) (q18 : Rep q16.stage i q17) => have q19 := (Transfer.Prog.rep_read _ _ _ _ _
                (@instMulHy._proof_1 ℕ instMulNat n 2) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q16.stage) (@Rep.reidx _ _ _ n _
                (Rep.reidx q3 q11) q16)) (@Transfer.tr_std _ ℕ _)) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => q2 (q11.run (q16.run i)) * Nat.cast 2) (@Transfer.Prog.models_empty q16.stage) q19 :);
                have q21 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q8) _ j _ (fun i => q12 (q16.run i)) q20 (Rep.reidx q13 q16) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q8 j) _ q21 :);
                have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q12 (q16.run i)).val) (@Transfer.Prog.models_empty q16.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q23 (@Transfer.tr_std q16.stage ℕ (Nat.cast 2)) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@instDivHy._proof_1 ℕ Nat.instDiv (hval j) 2) _ q24 :);
                have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q11.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q11) q16) :);
                have q27 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q17 q26 q18 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q27 :); have q45 := (fun (q29 : Reidx q16.stage)
                (q30 : ∀ (i : ShelfModel.Sample), (q12 (q16.run (q29.run i))).val / Nat.cast 2 = (q17 (q29.run i)).val) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2)
                (@Transfer.Prog.models_empty q29.stage) (@Transfer.tr_std q29.stage ℕ (Nat.cast 2)) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _
                (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx q3 q11) q16) q29)) (@Rep.reidx _ _ _ i q17 q18 q29)) :);
                have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q17 (q29.run i)).val) q31 q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (hval i)) _ q33 :);
                have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * hval i) _ (fun i => Nat.cast 2 * (q17 (q29.run i)).val) (@Transfer.Prog.models_empty q29.stage) q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
                (@instMulHy._proof_1 ℕ instMulNat n 2) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx
                (Rep.reidx q3 q11) q16) q29)) (@Transfer.tr_std q29.stage ℕ (Nat.cast 2))) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => q2 (q11.run (q16.run (q29.run i))) * Nat.cast 2)
                (@Transfer.Prog.models_empty q29.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q8) _ j _ (fun i => q12 (q16.run (q29.run i))) q37 (@Rep.reidx _ _ _ j _ (Rep.reidx q13 q16) q29) :);
                have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q8 j) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q12 (q16.run (q29.run i))).val) q35 q39 :);
                have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q40 :); have q43 := (fun (q42 : ShelfModel.Sample) => q0 _ _ (q30 q42) :); (Transfer.doneBase q29.stage _ (Transfer.finish _ _ q41 q43) :) :);
                (Transfer.dischargeProof _ _ _ he _ (Transfer.tr_eq _ _ _ (hval i) _ _ q25 q28) q45 :) :); (Transfer.discharge _ _ (HFin n) _ _ q15 q47 :) :); (Transfer.discharge _ _ (HFin q8) _ _ q10 q48 :) :);
                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q49 :)
              exact Transfer.doneClose _ _ q51); rename_i qc0; clear n total_twice hn qc0 this i j he t; intro n j i he); push_cast at *; omega)
      (by (suffices q0 : ∀ {n : ℕ} (j : Fin (n * Nat.cast 2)) (i : Fin n), j.val / Nat.cast 2 = i.val → Nat.cast 2 * (n - 1 - i.val) ≤ n * Nat.cast 2 - 1 - j.val from (by
              set_option backward.isDefEq.respectTransparency false in
              have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
              let q8 := n * 2
              have q31 := @instMulHy._proof_1 ℕ instMulNat 2 (opp n (hval i))
              have q33 := @instSubHy._proof_1 ℕ instSubNat (n - 1) (hval i)
              have q40 := @instSubHy._proof_1 ℕ instSubNat (q8 - 1) (hval j)
              have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q5 (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _
                (@instMulHy._proof_1 ℕ instMulNat n 2) _ q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => q2 i * Nat.cast 2) (@Transfer.Prog.models_empty q1) q7 :);
                have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q55 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Fin (q2 (q11.run i) * Nat.cast 2)) (q13 : Rep q11.stage j q12) =>
                have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
                Fin ρ.2) _ _ q14 :); have q54 := (fun (q16 : Reidx q11.stage) (q17 : (i : ShelfModel.Sample) → Fin (q2 (q11.run (q16.run i)))) (q18 : Rep q16.stage i q17) => have q19 := (Transfer.Prog.rep_read _ _ _ _ _
                (@instMulHy._proof_1 ℕ instMulNat n 2) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q16.stage) (@Rep.reidx _ _ _ n _
                (Rep.reidx q3 q11) q16)) (@Transfer.tr_std _ ℕ _)) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => q2 (q11.run (q16.run i)) * Nat.cast 2) (@Transfer.Prog.models_empty q16.stage) q19 :);
                have q21 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q8) _ j _ (fun i => q12 (q16.run i)) q20 (Rep.reidx q13 q16) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q8 j) _ q21 :);
                have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q12 (q16.run i)).val) (@Transfer.Prog.models_empty q16.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q23 (@Transfer.tr_std q16.stage ℕ (Nat.cast 2)) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@instDivHy._proof_1 ℕ Nat.instDiv (hval j) 2) _ q24 :);
                have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q11.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q11) q16) :);
                have q27 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q17 q26 q18 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q27 :); have q52 := (fun (q29 : Reidx q16.stage)
                (q30 : ∀ (i : ShelfModel.Sample), (q12 (q16.run (q29.run i))).val / Nat.cast 2 = (q17 (q29.run i)).val) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2)
                (@Transfer.Prog.models_empty q29.stage) (@Transfer.tr_std q29.stage ℕ (Nat.cast 2)) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat n 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx q3 q11) q16) q29)) (@Transfer.tr_std _ ℕ _)) :);
                have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n - 1) _ (fun i => q2 (q11.run (q16.run (q29.run i))) - 1) (@Transfer.Prog.models_empty q29.stage) q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
                (@hval._proof_1 n i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx q3 q11) q16) q29))
                (@Rep.reidx _ _ _ i q17 q18 q29)) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q17 (q29.run i)).val) q35 q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                (fixed ℕ) _ (opp n (hval i)) _ (fun i => q2 (q11.run (q16.run (q29.run i))) - 1 - (q17 (q29.run i)).val) q32 (Transfer.Prog.rep_read _ _ _ _ _ q33 _ q37) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                (2 * opp n (hval i)) _ (fun i => Nat.cast 2 * (q2 (q11.run (q16.run (q29.run i))) - 1 - (q17 (q29.run i)).val)) (@Transfer.Prog.models_empty q29.stage) (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q38) :);
                have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n 2) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q29.stage)
                (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx q3 q11) q16) q29)) (@Transfer.tr_std q29.stage ℕ (Nat.cast 2))) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => q2 (q11.run (q16.run
                (q29.run i))) * Nat.cast 2) (@Transfer.Prog.models_empty q29.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q42 (@Transfer.tr_std q29.stage ℕ 1) :);
                have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat q8 1) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q8 - 1) _ (fun i => q2 (q11.run (q16.run
                (q29.run i))) * Nat.cast 2 - 1) (@Transfer.Prog.models_empty q29.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q12 (q16.run (q29.run i))).val) q45
                (@Transfer.Prog.rep_read _ _ _ _ _ _ (@hval._proof_1 q8 j) _ (@Transfer.Prog.models_push _ _ _ _ _ j _ _ q42 (@Rep.reidx _ _ _ j _ (Rep.reidx q13 q16) q29))) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                (fixed ℕ) _ (opp q8 (hval j)) _ (fun i => q2 (q11.run (q16.run (q29.run i))) * Nat.cast 2 - 1 - (q12 (q16.run (q29.run i))).val) q39 (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q46) :); have q48 := (Transfer.Prog.tr_readProp _
                (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q47 :); have q50 := (fun (q49 : ShelfModel.Sample) => q0 _ _ (q30 q49) :); (Transfer.doneBase q29.stage _ (Transfer.finish _ _ q48 q50) :) :); (Transfer.dischargeProof _ _ _ he _
                (Transfer.tr_eq _ _ _ (hval i) _ _ q25 q28) q52 :) :); (Transfer.discharge _ _ (HFin n) _ _ q15 q54 :) :); (Transfer.discharge _ _ (HFin q8) _ _ q10 q55 :) :);
                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q56 :)
              exact Transfer.doneClose _ _ q58); rename_i qc0; clear n total_twice hn qc0 this i j he t; intro n j i he); push_cast at *; omega) _
  dsimp only [total]
  rw [sum_two (lf := by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (legal_entry R I) (legal_auto (n * 2) I)) (legal_auto d I)) (plot_proof fun i => two_mod hn)) (legal_auto (twice F) I)) (R.entry d (two_mod hn)
    (twice F)), ←Scale.sum_add, ← Scale.sum_mul]
  · refine Scale.sum_mono (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_mul J) (legal_auto 4 J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_entry R J) (legal_auto n J)) (legal_auto (d + 1) J))
      (plot_proof fun i => hn)) (legal_auto F J)) ‹Plot x›)) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_add J) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_entry R J) (legal_auto (n * 2) J))
                                                                   (legal_auto d J)) (plot_proof fun i => two_mod hn)) (legal_auto (twice F) J)) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin (ρ.1.2 * ↑2))
                                                                   (fun ρ => finProdFinEquiv (ρ.2, 0)) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                                   (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›)))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_entry R J) (legal_auto (n * 2) J)) (legal_auto d J)) (plot_proof
      fun i => two_mod hn)) (legal_auto (twice F) J)) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin (ρ.1.2 * ↑2)) (fun ρ => finProdFinEquiv (ρ.2, 1)) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ =>
      Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›)))) (fun i => ?_)
    rw [show (4 : G.R) = 2 + 2 by norm_num,add_mul]
    exact add_le_add
      (step _ _ (by rw [even_val]; (suffices q0 : ∀ {n : ℕ} (i : Fin n), i.val * Nat.cast (nat_lit 2) / Nat.cast (nat_lit 2) = i.val from (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q22 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i)))
                                         (q8 : Rep q6.stage i q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :);
                                         have q11 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q7 q10 q8 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q11 :);
                                         have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 i).val) (@Transfer.Prog.models_empty q6.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                         (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q13 (@Transfer.tr_std q6.stage ℕ (Nat.cast 2)) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (hval i) 2) _ q14 :);
                                         have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i * 2) _ (fun i => (q7 i).val * Nat.cast 2) (@Transfer.Prog.models_empty q6.stage) q15 :);
                                         have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q16 (@Transfer.tr_std q6.stage ℕ (Nat.cast 2)) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
                                         (@instDivHy._proof_1 ℕ Nat.instDiv (hval i * 2) 2) _ q17 :); have q20 := (fun (q19 : ShelfModel.Sample) => @q0 (q2 (q6.run q19)) (q7 q19) :); have q21 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _
                                         (hval i) _ _ q18 q12) q20 :); (Transfer.doneBase q6.stage _ q21 :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
                                       exact Transfer.doneClose _ _ q25); rename_i qc0; clear n total_twice hn qc0 this step i; intro n i); push_cast; omega))
      (step _ _ (by rw [odd_val]; (suffices q0 : ∀ {n : ℕ} (i : Fin n), (i.val * Nat.cast 2 + 1) / Nat.cast 2 = i.val from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      let q10 := hval i * 2
                                      have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q26 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i)))
                                        (q8 : Rep q6.stage i q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :);
                                        have q12 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q7 q11 q8 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q12 :);
                                        have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 i).val) (@Transfer.Prog.models_empty q6.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                        (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q14 (@Transfer.tr_std q6.stage ℕ (Nat.cast 2)) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (hval i) 2) _ q15 :);
                                        have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => (q7 i).val * Nat.cast 2) (@Transfer.Prog.models_empty q6.stage) q16 :); have q18 := (Transfer.Prog.models_push _
                                        (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q17 (@Transfer.tr_std q6.stage ℕ 1) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q10 1) _ q18 :);
                                        have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q10 + 1) _ (fun i => (q7 i).val * Nat.cast 2 + 1) (@Transfer.Prog.models_empty q6.stage) q19 :);
                                        have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q20 (@Transfer.tr_std q6.stage ℕ (Nat.cast 2)) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
                                        (@instDivHy._proof_1 ℕ Nat.instDiv (q10 + 1) 2) _ q21 :); have q24 := (fun (q23 : ShelfModel.Sample) => @q0 (q2 (q6.run q23)) (q7 q23) :); have q25 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _
                                        (hval i) _ _ q22 q13) q24 :); (Transfer.doneBase q6.stage _ q25 :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q27 :)
                                      exact Transfer.doneClose _ _ q29); rename_i qc0; clear n total_twice hn qc0 this step i; intro n i); push_cast; omega))
  exacts [fun I => Plot.app (Plot.app (Plot.app (Plot.app (legal_entry R I) (legal_auto n I)) (legal_auto (d + 1) I)) (plot_proof fun i => hn)) (legal_auto F I), fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app
    (Plot.app (legal_entry R J) (legal_auto (n * 2) J)) (legal_auto d J)) (plot_proof fun i => two_mod hn)) (legal_auto (twice F) J)) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin (ρ.1.2 * ↑2)) (fun ρ =>
    finProdFinEquiv (ρ.2, 0)) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›)), fun I => plot_fun fun J r x a => Plot.app
    (Plot.app (Plot.app (Plot.app (Plot.app (legal_entry R J) (legal_auto (n * 2) J)) (legal_auto d J)) (plot_proof fun i => two_mod hn)) (legal_auto (twice F) J)) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin
    (ρ.1.2 * ↑2)) (fun ρ => finProdFinEquiv (ρ.2, 1)) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›))]

/-- Shrink choices (uniform storage). -/
abbrev Seeds (w l : ℕˢ) := HFin w ⟶ᵢ (HFin l ×ᵢ HFin w)

variable {w l : ℕˢ}

/-- Shrink from `n+1` to `n`. -/
def down (n : ℕˢ) (F : Hy Stack) (s : Seeds w l) : Hy Stack :=
  Transfer.Prog.read ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × (Fin (delta% (delta% (delta% ρ.1).1).2) → Fin (delta% ρ.2) × Fin (delta% (delta% (delta% ρ.1).1).2))) × Stack) (fun ρ => ℕ → Sheet) (fun ρ i =>
    if h : i < (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) then packBit i ((delta% (delta% (delta% (delta% ρ.1).1).1).2) - 1 - i) (delta% ((delta% (delta% ρ.1).2) ⟨i, h⟩).1).val (delta% ((delta% (delta% ρ.1).2) ⟨i, h⟩).2).val
    ((delta% ρ.2) (i + 1)) ((delta% ρ.2) i) else 0) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × (Fin (delta% (delta% (delta% ρ.1).1).2) → Fin (delta% ρ.2) × Fin (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => Stack)
    (fixed Stack) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Fin (delta% (delta% (delta% ρ.1).1).2) → Fin (delta% ρ.2) × Fin (delta% (delta% (delta% ρ.1).1).2)) (Seeds w l) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty w) n) l) s) F) (fixed Stack) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 w q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ w _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin w) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q9 :);
         have q34 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q32 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 l q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ l _ q6
         (@Transfer.Prog.models_empty q1) q7 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin l) _ (fun i => Fin (q6 i))
         (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin w) _ (fun i => Fin (q2 i)) q13 q9 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 × ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj (HFin l) (HFin w)) _ (fun i => Fin (q6 i) × Fin (q2 i)) q10 q15 :); have q17 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q31 := (fun (q18 : Reidx q1) (q19 : (i : ShelfModel.Sample) → Fin (q2 (q18.run i)) → Fin (q6 (q18.run i)) × Fin (q2 (q18.run i))) (q20 : Rep q18.stage s q19) =>
         have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ w _ (fun i => q2 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q3 q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _
         (fun i => q4 (q18.run i)) q23 (Rep.reidx q5 q18) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ l _ (fun i => q6 (q18.run i)) q24 (Rep.reidx q7 q18) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
         Fin ρ.1.1.2 → Fin ρ.2 × Fin ρ.1.1.2) (Seeds w l) _ s _ q19 q25 q20 :); have q29 := (fun (q21 : ShelfModel.Sample → Stack) (q22 : Rep q18.stage F q21) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Stack)
         (fixed Stack) _ F _ q21 q26 q22 :); have q28 := (Transfer.Prog.fits _ (fun ρ => ℕ → Sheet) (fun ρ i => if h : i < ρ.1.1.1.1.2 then packBit i (ρ.1.1.1.2 - 1 - i) (ρ.1.2 ⟨i, h⟩).1.val (ρ.1.2 ⟨i, h⟩).2.val (ρ.2 (i + 1))
         (ρ.2 i) else 0) _ (fixed Stack) _ q27 (@Transfer.tr_std q18.stage Type Stack) :); (Transfer.doneBase q18.stage _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18.stage Type Stack) q29 :) :);
         (Transfer.discharge _ _ (Seeds w l) _ _ q17 q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q36 :)
       exact Transfer.doneClose _ _ q38))

lemma score_congr {m n m' n' : ℕˢ}
    {hm : G.Mod m} {hn : G.Mod n} {hm' : G.Mod m'} {hn' : G.Mod n'}
    {A A' : Hy Sheet} (em : m = m') (en : n = n') (e : A = A') :
    R.score d m n hm hn A = R.score d m' n' hm' hn' A' := by subst_vars; rfl

set_option maxHeartbeats 4000000 in
/-- Shrink bound for total. Maximize scores (allow extra candidates to simplify indexing)
and sum shrink inequalities via `urn`. -/
lemma total_down [Flat Y] (h : R.Rules k) (hd : d ≤ k)
    (hn : G.Mod n) (hw : G.Mod w) (nw : n < w) (hl : G.Mod l) (lp : 0 < l) (F : Hy Stack) :
    ∃ s : Seeds w l,
      (G.res l-1) * ((G.res n-2) * R.total d (n+1) (succMod hn) F) ≤
        (G.res l * G.res n) * R.total d n hn (down n F s) := by
  have := Scale.small_hFin hn
  have := Scale.small_hFin (succMod hn)
  have := Scale.small_hFin hw
  have := Scale.small_hFin hl
  have ne : Nonempty (HFin l ×ᵢ HFin w) := by
    (suffices q0 : ∀ {l : ℕ}, 0 < l → ∀ {n w : ℕ}, n < w → Nonempty (Fin l × Fin w) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q37 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q35 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 l q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ l _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q34 := (fun
          (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q32 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q7.stage n q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q9
          (@Transfer.Prog.models_empty q7.stage) q10 :); have q30 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q7.stage w q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ w _ q11 q13 q12 :);
          have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q14 :); have q29 := (fun (q16 : Reidx q7.stage) (q17 : ∀ (i : ShelfModel.Sample), q9 (q16.run i) < q11 (q16.run i)) => have q18 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ l _ (fun i => q2 (q7.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q7) q16) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :);
          have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin l) _ (fun i => Fin (q2 (q7.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) q19 :); have q21 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ w _ (fun i => q11 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q12 q16) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :);
          have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin w) _ (fun i => Fin (q11 (q16.run i))) q20 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :);
          have q25 := (Transfer.tr_nonempty (ProdObj (HFin l) (HFin w)) _ q24 :); have q27 := (fun (q26 : ShelfModel.Sample) => q0 (q8 (q16.run q26)) (q17 q26) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q25 q27) :) :);
          (Transfer.dischargeProof _ _ _ nw _ q15 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℕ) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℕ) q32 :) :);
          (Transfer.dischargeProof _ _ _ lp _ q6 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q35 :)
        exact Transfer.doneClose _ _ q37); rename_i qc2 qc1 qc0; clear n w l total_down hn hw nw hl lp qc2 qc1 qc0 this; intro l lp n w nw)
    exact ⟨(⟨_,lp⟩,⟨_,nw⟩)⟩
  let packed (i : HFin n) (v : HFin l ×ᵢ HFin w) :=
    shrinkSheet (hval i) (opp n (hval i)) (hval (ifst v)) (hval (isnd v))
      (layer F (hval i+1)) (layer F (hval i))
  let f (i : HFin n) v :=
    R.score d (hval i) (opp n (hval i)) (mod_val i hn) (opp_mod hn _) (packed i v)
  have lf : Legal f := by unfold f packed; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_score J_1) (legal_auto d J_1)) (Transfer.Prog.plot_read
                            ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                            (fixed ℕ) Transfer.Prog.empty n) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ =>
                            ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (n - 1)) J_1) (Transfer.Prog.plot_read
                            ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                            (fixed ℕ) Transfer.Prog.empty n) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))))) (plot_proof fun i => mod_val (x (ieval r i)) hn)) (plot_proof fun i =>
                            opp_mod hn (hval (x (ieval r i))))) (Transfer.Prog.plot_read ((_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × Sheet) × Sheet) (fun ρ => Sheet) (fun ρ =>
    packBit ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × Sheet) (fun ρ => Sheet) (Transfer.Prog.plot_push
    ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => Sheet) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
    (plot_id J_1)))))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
    (fixed ℕ) Transfer.Prog.empty (n - 1)) J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))))) (Transfer.Prog.plot_read
    ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty l) J_1)
    (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin l)) (HFin w)) J_1) ‹Plot x_1›))))) (Transfer.Prog.plot_read
    ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty w) J_1)
    (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin l)) (HFin w)) J_1) ‹Plot x_1›))))) (Transfer.Prog.plot_read
    ((_ : (_ : PUnit.{1}) × Stack) × ℕ) (fun ρ => Sheet) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Stack) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Stack)
    (fixed Stack) Transfer.Prog.empty F) J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ =>
    Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) (legal_auto 1 J_1))))))
    (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × Stack) × ℕ) (fun ρ => Sheet) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Stack) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Stack)
    (fixed Stack) Transfer.Prog.empty F) J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))))))
  obtain ⟨v,lv,max⟩ := lf.choose_max (by exact fun I => plot_fun fun J r x a => legal_auto (HFin l ×ᵢ HFin w) J)
  obtain ⟨v,rfl⟩ := lv.internal

  obtain ⟨s,image⟩ :
      ∃ s : Seeds w l, ∀ i : HFin n, layer (down n F s) (hval i) = packed i (v i) := by
    unfold packed
    (suffices q0 : ∀ {n w : ℕ}, n < w → ∀ {l : ℕ}, Nonempty (Fin l × Fin w) → ∀ (F : Stack) (v : Fin n → Fin l × Fin w), ∃ (s : Fin w → Fin l × Fin w), ∀ (i : Fin n), (fun (i : ℕ) => if h : i < w then packBit i (n - OfNat.ofNat
       (nat_lit 1) - i) (s ⟨i, h⟩).1.val (s ⟨i, h⟩).2.val (F (i + OfNat.ofNat (nat_lit 1))) (F i) else OfNat.ofNat (nat_lit 0)) i.val = packBit i.val (n - OfNat.ofNat (nat_lit 1) - i.val) (v i).1.val (v i).2.val (F (i.val + OfNat.ofNat
       (nat_lit 1))) (F i.val) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q15 := GermKit.U.standard Type
        let q21 := ProdObj (HFin l) (HFin w)
        let q26 := fixed Stack
        have q209 := fun (q1 : ShelfModel.Stage) => have q207 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q205 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 w q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ w _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
          have q204 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ w _ (fun i => q4 (q9.run i))
          (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :); have q202 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q9.stage l q11) =>
          have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ l _ q11 (@Transfer.Prog.models_empty q9.stage) q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :);
          have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (HFin l) _ (fun i => Fin (q11 i)) (@Transfer.Prog.models_empty q9.stage) q14 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (HFin w) _ (fun i =>
          Fin (q4 (q9.run i))) q16 q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :); have q200 := (fun (q22 : Reidx q9.stage) (q23 : ∀ (i : ShelfModel.Sample), Nonempty (Fin (q11 (q22.run i)) × Fin (q4
          (q9.run (q22.run i))))) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q9.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q3 q9) q22) :);
          have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (HFin n) _ (fun i => Fin (q2 (q9.run (q22.run i))))
          (@Transfer.Prog.models_empty q22.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ l _ (fun i => q11 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q12 q22) :);
          have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (HFin l) _ (fun i => Fin (q11 (q22.run i))) (@Transfer.Prog.models_empty q22.stage) q31 :);
          have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (HFin w) _ (fun i => Fin (q4 (q9.run (q22.run i)))) q32 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ w _ _
          (@Transfer.Prog.models_empty q22.stage) (@Rep.reidx _ _ _ w _ (Rep.reidx q5 q9) q22))) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q15 _ q21 _ (fun i => Fin (q11 (q22.run i)) × Fin (q4 (q9.run (q22.run i)))) q29 q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q198 := (fun (q24 : ShelfModel.Sample → Stack)
          (q25 : Rep q22.stage F q24) => have q196 := (fun (q37 : Reidx q22.stage) (q38 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q22.run (q37.run i)))) → Fin (q11 (q22.run (q37.run i))) × Fin (q4 (q9.run (q22.run (q37.run i)))))
          (q39 : Rep q37.stage v q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ w _ (fun i => q4 (q9.run (q22.run (q37.run i)))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q5 q9) q22) q37) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (HFin w) _ (fun i => Fin (q4 (q9.run (q22.run (q37.run i)))))
          (@Transfer.Prog.models_empty q37.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (HFin l) _ (fun i => Fin (q11 (q22.run (q37.run i)))) (@Transfer.Prog.models_empty q37.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ l _ _ (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ _ _ l _ (Rep.reidx q12 q22) q37))) :); have q44 := (Transfer.Prog.models_push _
          (fun ρ => Type) q15 _ (HFin w) _ (fun i => Fin (q4 (q9.run (q22.run (q37.run i))))) q43 q41 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q15 _ q21 _ (fun i => Fin (q11 (q22.run (q37.run i))) × Fin (q4 (q9.run (q22.run (q37.run i))))) q42 q45 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :); have q190 := (fun (q48 : NSA.Obj.El
          (Seeds w l)) (q49 : Reidx q37.stage) (q50 : (i : ShelfModel.Sample) → Fin (q4 (q9.run (q22.run (q37.run (q49.run i))))) → Fin (q11 (q22.run (q37.run (q49.run i)))) × Fin (q4 (q9.run (q22.run (q37.run (q49.run i))))))
          (q51 : Rep q49.stage q48 q50) => have q52 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q22) q37) q49 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q9.run (q22.run (q37.run
          (q49.run i))))) (@Transfer.Prog.models_empty q49.stage) q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q53 :); have q109 := (fun (q72 : ShelfModel.Stage) => have q107 := (fun (q73 : ShelfModel.Sample → ℕ)
          (q74 : Rep q72 w q73) => have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ w _ q73 (@Transfer.Prog.models_empty q72) q74 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q79 :);
          have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (HFin w) _ (fun i => Fin (q73 i)) (@Transfer.Prog.models_empty q72) q80 :); have q105 := (fun (q75 : ShelfModel.Sample → ℕ) (q76 : Rep q72 n q75) => have q103 := (fun
          (q77 : ShelfModel.Sample → ℕ) (q78 : Rep q72 l q77) => have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ l _ q77 (@Transfer.Prog.models_empty q72) q78 :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (HFin l) _ (fun i => Fin (q77 i)) (@Transfer.Prog.models_empty q72) q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _
          (HFin w) _ (fun i => Fin (q73 i)) q84 q80 :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q21 _ (fun i => Fin (q77 i) × Fin
          (q73 i)) q81 q86 :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q87 :); have q102 := (fun (q89 : Reidx q72) (q90 : (i : ShelfModel.Sample) → Fin (q73 (q89.run i)) → Fin (q77 (q89.run i)) × Fin (q73
          (q89.run i))) (q91 : Rep q89.stage q48 q90) => have q94 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ w _ (fun i => q73 (q89.run i)) (@Transfer.Prog.models_empty q89.stage) (Rep.reidx q74 q89) :);
          have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q75 (q89.run i)) q94 (Rep.reidx q76 q89) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ l _ (fun i => q77 (q89.run i)) q95
          (Rep.reidx q78 q89) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → Fin ρ.2 × Fin ρ.1.1.2) (Seeds w l) _ q48 _ q90 q96 q91 :); have q100 := (fun (q92 : ShelfModel.Sample → Stack) (q93 : Rep q89.stage F q92) =>
          have q98 := (Transfer.Prog.models_push _ (fun ρ => Stack) q26 _ F _ q92 q97 q93 :); have q99 := (Transfer.Prog.fits _ (fun ρ => ℕ → Sheet) (fun ρ i => if h : i < ρ.1.1.1.1.2 then packBit i (ρ.1.1.1.2 - 1 - i) (ρ.1.2 ⟨i, h⟩).1.val
          (ρ.1.2 ⟨i, h⟩).2.val (ρ.2 (i + 1)) (ρ.2 i) else 0) _ q26 _ q98 (@Transfer.tr_std q89.stage Type Stack) :); (Transfer.doneBase q89.stage _ q99 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q89.stage Type Stack) q100 :) :); (Transfer.discharge _ _ (Seeds w l) _ _ q88 q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q72 Type ℕ) q103 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q72 Type ℕ) q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q72 Type ℕ) q107 :) :); have q112 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q22) q37) q49 :); have q188 := (fun (q55 : NSA.Obj.El
          (HFin n)) (q56 : Reidx q49.stage) (q57 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q22.run (q37.run (q49.run (q56.run i))))))) (q58 : Rep q56.stage q55 q57) => have q71 := (fun (q59 : ShelfModel.Stage) => have q69 := (fun
          (q60 : ShelfModel.Sample → Stack) (q61 : Rep q59 (down n F q48) q60) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Stack) q26 _ (down n F q48) _ q60 (@Transfer.Prog.models_empty q59) q61 :); have q67 := (fun
          (q62 : ShelfModel.Sample → ℕ) (q63 : Rep q59 (hval q55) q62) => have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q55) _ q62 q64 q63 :); have q66 := (Transfer.Prog.fits _ (fun ρ => Sheet) (fun ρ =>
          ρ.1.2 ρ.2) _ (fixed Sheet) _ q65 (@Transfer.tr_std q59 Type Sheet) :); (Transfer.doneBase q59 _ q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 Type ℕ) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q59 Type Stack) q69 :) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ w _ (fun i => q4 (q9.run (q22.run (q37.run (q49.run (q56.run i)))))) (@Transfer.Prog.models_empty q56.stage)
          (@Rep.reidx _ _ _ w _ (@Rep.reidx _ _ _ w _ (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q22) q37) q49) q56) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q9.run (q22.run (q37.run (q49.run
          (q56.run i)))))) q110 (Rep.reidx q52 q56) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ l _ (fun i => q11 (q22.run (q37.run (q49.run (q56.run i))))) q111 (Rep.reidx q112 q56) :);
          have q114 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → Fin ρ.2 × Fin ρ.1.1.2) (Seeds w l) _ q48 _ (fun i => q50 (q56.run i)) q113 (@Rep.reidx _ _ _ q48 q50 q51 q56) :); have q115 := (Rep.reidx (Rep.reidx
          (Rep.reidx q25 q37) q49) q56 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Stack) q26 _ F _ (fun i => q24 (q37.run (q49.run (q56.run i)))) q114 q115 :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q109) _ q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Stack) q26 _ (down n F q48) _ (fun i i_1 => if h : i_1 < q4 (q9.run (q22.run (q37.run (q49.run (q56.run i))))) then packBit i_1 (q2
          (q9.run (q22.run (q37.run (q49.run (q56.run i))))) - 1 - i_1) (q50 (q56.run i) ⟨i_1, h⟩).1.val (q50 (q56.run i) ⟨i_1, h⟩).2.val (q24 (q37.run (q49.run (q56.run i))) (i_1 + 1)) (q24 (q37.run (q49.run (q56.run i))) i_1) else 0)
          (@Transfer.Prog.models_empty q56.stage) q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q9.run (q22.run (q37.run (q49.run (q56.run i)))))) (@Transfer.Prog.models_empty q56.stage)
          (Rep.reidx q52 q56) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ q55 _ q57 q119 q58 :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n q55) _ q120 :);
          have q122 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q55) _ (fun i => (q57 i).val) q118 q121 :); have q123 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q71) _ q122 :); let q124 := (ifst
          (ieval v q55) :); let q125 := (isnd (ieval v q55) :); let q126 := (hval q55 + 1 :); let q127 := (layer F q126 :); have q128 := (shrinkSheet._proof_1 (hval q55) (opp n (hval q55)) (hval q124) (hval q125) q127 (layer F
          (hval q55)) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q55) _ (fun i => (q57 i).val) (@Transfer.Prog.models_empty q56.stage) q121 :); have q130 := (@instSubHy._proof_1 ℕ instSubNat (n - 1)
          (hval q55) :); have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat n 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q119 (@Transfer.tr_std _ ℕ _)) :); have q132 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ (n - 1) _ (fun i => q2 (q9.run (q22.run (q37.run (q49.run (q56.run i))))) - 1) (@Transfer.Prog.models_empty q56.stage) q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (hval q55) _ (fun i => (q57 i).val) q132 q121 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (opp n (hval q55)) _ (fun i => q2 (q9.run (q22.run (q37.run (q49.run (q56.run i))))) - 1 - (q57 i).val) q129
          (Transfer.Prog.rep_read _ _ _ _ _ q130 _ q133) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (HFin l) _ (fun i => Fin (q11 (q22.run (q37.run (q49.run (q56.run i)))))) (@Transfer.Prog.models_empty q56.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ l _ _ (@Transfer.Prog.models_empty q56.stage) (Rep.reidx q112 q56))) :); have q136 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q110 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (HFin w) _ (fun i => Fin (q4 (q9.run (q22.run (q37.run (q49.run (q56.run i))))))) q135 q136 :); have q138 := (Transfer.Prog.models_push _
          (fun ρ => Type) q15 _ (HFin n) _ (fun i => Fin (q2 (q9.run (q22.run (q37.run (q49.run (q56.run i))))))) (@Transfer.Prog.models_empty q56.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q119) :);
          have q139 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q137 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q21 _ (fun i => Fin (q11 (q22.run (q37.run (q49.run (q56.run i))))) × Fin (q4 (q9.run
          (q22.run (q37.run (q49.run (q56.run i))))))) q138 q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin n) q21) _ v _ (fun i => q38 (q49.run (q56.run i))) q140 (Rep.reidx
          (@Rep.reidx _ _ _ v q38 q39 q49) q56) :); have q142 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin n) _ q55 _ q57 q141 q58 :); have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1
          (HFin n) q21 v q55) _ q142 :); have q144 := (@Transfer.Prog.models_push q56.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q21 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q15
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q15 Transfer.Prog.empty (HFin l)) (HFin w)) (ieval v q55) (fun i => ⟨⟨PUnit.unit, Fin (q11 (q22.run (q37.run (q49.run (q56.run i)))))⟩, Fin (q4 (q9.run (q22.run (q37.run (q49.run
          (q56.run i))))))⟩) (fun i => q38 (q49.run (q56.run i)) (q57 i)) q137 q143 :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 (HFin l) (HFin w) (ieval v q55)) _ q144 :); have q146 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ l _ (fun i => q11 (q22.run (q37.run (q49.run (q56.run i))))) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx q112 q56) :); have q147 := (@Transfer.Prog.models_push q56.stage ((_ : PUnit.{1}) × ℕ)
          (fun ρ => Fin ρ.2) (HFin l) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty l) q124 (fun i => ⟨PUnit.unit, q11 (q22.run (q37.run (q49.run (q56.run i))))⟩) (fun i => (q38 (q49.run (q56.run i))
          (q57 i)).1) q146 q145 :); have q148 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 l q124) _ q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q124) _ (fun i => (q38 (q49.run (q56.run i))
          (q57 i)).1.val) q134 q148 :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 (HFin l) (HFin w) (ieval v q55)) _ q144 :); have q151 := (@Transfer.Prog.models_push q56.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2)
          (HFin w) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty w) q125 (fun i => ⟨PUnit.unit, q4 (q9.run (q22.run (q37.run (q49.run (q56.run i)))))⟩) (fun i => (q38 (q49.run (q56.run i))
          (q57 i)).2) q110 q150 :); have q152 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 w q125) _ q151 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q125) _ (fun i => (q38 (q49.run (q56.run i))
          (q57 i)).2.val) q149 q152 :); have q166 := (fun (q154 : ShelfModel.Stage) => have q164 := (fun (q155 : ShelfModel.Sample → Stack) (q156 : Rep q154 F q155) => have q159 := (Transfer.Prog.models_push _ (fun ρ =>
          Stack) q26 _ F _ q155 (@Transfer.Prog.models_empty q154) q156 :); have q162 := (fun (q157 : ShelfModel.Sample → ℕ) (q158 : Rep q154 q126 q157) => have q160 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q126 _ q157 q159 q158 :); have q161 := (Transfer.Prog.fits _ (fun ρ => Sheet) (fun ρ => ρ.1.2 ρ.2) _ (fixed Sheet) _ q160 (@Transfer.tr_std q154 Type Sheet) :); (Transfer.doneBase q154 _ q161 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q154 Type ℕ) q162 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q154 Type Stack) q164 :) :); have q167 := (Transfer.Prog.models_push _ (fun ρ => Stack) q26 _ F _
          (fun i => q24 (q37.run (q49.run (q56.run i)))) (@Transfer.Prog.models_empty q56.stage) q115 :); have q168 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval q55) 1) _
          (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q129 (@Transfer.tr_std _ ℕ _)) :); have q169 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q126 _ (fun i => (q57 i).val + 1) q167 q168 :);
          have q170 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q166) _ q169 :); have q171 := (Transfer.Prog.models_push _ (fun ρ => Sheet) (fixed Sheet) _ q127 _ (fun i => q24 (q37.run (q49.run (q56.run i)))
          ((q57 i).val + 1)) q153 q170 :); have q184 := (fun (q172 : ShelfModel.Stage) => have q182 := (fun (q173 : ShelfModel.Sample → Stack) (q174 : Rep q172 F q173) => have q177 := (Transfer.Prog.models_push _ (fun ρ =>
          Stack) q26 _ F _ q173 (@Transfer.Prog.models_empty q172) q174 :); have q180 := (fun (q175 : ShelfModel.Sample → ℕ) (q176 : Rep q172 (hval q55) q175) => have q178 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (hval q55) _ q175 q177 q176 :); have q179 := (Transfer.Prog.fits _ (fun ρ => Sheet) (fun ρ => ρ.1.2 ρ.2) _ (fixed Sheet) _ q178 (@Transfer.tr_std q172 Type Sheet) :); (Transfer.doneBase q172 _ q179 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q172 Type ℕ) q180 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q172 Type Stack) q182 :) :); have q185 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q184) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q167 q121) :); have q186 := (Transfer.Prog.models_push _ (fun ρ => Sheet) (fixed Sheet) _ (layer F (hval q55)) _ (fun i => q24 (q37.run (q49.run
          (q56.run i))) (q57 i).val) q171 q185 :); (Transfer.tr_eq _ _ (layer (down n F q48) (hval q55)) (shrinkSheet (hval q55) (opp n (hval q55)) (hval q124) (hval q125) q127 (layer F (hval q55))) _ _ q123
          (Transfer.Prog.rep_read _ _ _ _ _ q128 _ q186) :) :); (@Transfer.tr_all q49.stage (HFin n) (fun i => Fin (q2 (q9.run (q22.run (q37.run (q49.run i)))))) (fun i => layer (down n F q48) (hval i) = shrinkSheet (hval i) (opp n
          (hval i)) (hval (ifst (ieval v i))) (hval (isnd (ieval v i))) (layer F (hval i + 1)) (layer F (hval i))) (fun i i_1 => (if h : i_1.val < q4 (q9.run (q22.run (q37.run (q49.run i)))) then packBit i_1.val (q2 (q9.run (q22.run
          (q37.run (q49.run i)))) - 1 - i_1.val) (q50 i ⟨i_1.val, h⟩).1.val (q50 i ⟨i_1.val, h⟩).2.val (q24 (q37.run (q49.run i)) (i_1.val + 1)) (q24 (q37.run (q49.run i)) i_1.val) else 0) = packBit i_1.val (q2 (q9.run (q22.run (q37.run
          (q49.run i)))) - 1 - i_1.val) (q38 (q49.run i) i_1).1.val (q38 (q49.run i) i_1).2.val (q24 (q37.run (q49.run i)) (i_1.val + 1)) (q24 (q37.run (q49.run i)) i_1.val)) q54 q188 :) :); have q191 := (@Transfer.tr_ex q37.stage
          (Seeds w l) (fun i => Fin (q4 (q9.run (q22.run (q37.run i)))) → Fin (q11 (q22.run (q37.run i))) × Fin (q4 (q9.run (q22.run (q37.run i))))) (fun s => ∀ (i : NSA.Obj.El (HFin n)), layer (down n F s) (hval i) = shrinkSheet (hval i)
          (opp n (hval i)) (hval (ifst (ieval v i))) (hval (isnd (ieval v i))) (layer F (hval i + 1)) (layer F (hval i))) (fun i s => ∀ (i_1 : Fin (q2 (q9.run (q22.run (q37.run i))))), (if h : i_1.val < q4 (q9.run (q22.run
          (q37.run i))) then packBit i_1.val (q2 (q9.run (q22.run (q37.run i))) - 1 - i_1.val) (s ⟨i_1.val, h⟩).1.val (s ⟨i_1.val, h⟩).2.val (q24 (q37.run i) (i_1.val + 1)) (q24 (q37.run i) i_1.val) else 0) = packBit i_1.val (q2 (q9.run
          (q22.run (q37.run i))) - 1 - i_1.val) (q38 i i_1).1.val (q38 i i_1).2.val (q24 (q37.run i) (i_1.val + 1)) (q24 (q37.run i) i_1.val)) q47 q190 :); have q194 := (fun (q192 : ShelfModel.Sample) => q0 (q10 (q22.run (q37.run q192)))
          (q23 (q37.run q192)) (q24 (q37.run q192)) (q38 q192) :); (Transfer.doneBase q37.stage _ (Transfer.finish _ _ q191 q194) :) :); (Transfer.discharge _ _ (Arr (HFin n) q21) _ _ q36 q196 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q22.stage Type Stack) q198 :) :); (Transfer.dischargeProof _ _ _ ne _ (Transfer.tr_nonempty q21 _ q20) q200 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q202 :) :);
          (Transfer.dischargeProof _ _ _ nw _ q8 q204 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q205 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q207 :)
        exact Transfer.doneClose _ _ q209); rename_i qc2 qc1 qc0; clear n w l total_down hn hw nw hl lp F qc2 qc1 qc0 this ne packed f lf v lv max; intro n w nw l ne F v)
    refine ⟨(fun i => if h : i.val < n then v ⟨i.val,h⟩ else ne.some), fun i => ?_⟩
    simp [i.isLt.trans nw]
  refine ⟨s,?_⟩
  have l1 : (1 : ℝˢ) ≤ l := by (suffices q0 : ∀ {l : Nat}, @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) l → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1)
                                  (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast l) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q19 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q17 := (fun
                                     (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 l q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ l _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                     ρ.1.2 < ρ.2) _ _ q5 :); have q16 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1)
                                     (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage ℝ 1) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ l _ (fun i => q2 (q7.run i))
                                     (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast l) _ q10 :); have q12 := (Transfer.Prog.models_push _
                                     (fun ρ => ℝ) (fixed ℝ) _ (hnatCast l) _ (fun i => Nat.cast (q2 (q7.run i))) q9 q11 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12 :); have q15 := (Transfer.finish _ _ q13
                                     (fun (q14 : ShelfModel.Sample) => q0 (q8 q14)) :); (Transfer.doneBase q7.stage _ q15 :) :); (Transfer.dischargeProof _ _ _ lp _ q6 q16 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
                                   exact Transfer.doneClose _ _ q19); clear l total_down hl lp this ne packed f lf v lv max s image; intro l lp); exact_mod_cast lp
  unfold total
  dsimp only
  refine urn (lf := by (set_option backward.isDefEq.respectTransparency false in
                        let q5 := n + 1
                        let q6 := HFin q5
                        have q11 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                        have q42 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Stack)))
                        have q47 := @mod_val G q5
                        have q48 := succMod hn
                        have q50 := fun (q49 : NSA.Obj.El q6) => opp_mod q48 (hval q49)
                        exact fun (q1 : Probe) => have q46 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q6) (q7 : Plot q4) => have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                          (fixed ℕ)) d q2 :); have q10 := (fun (q9 : NSA.Obj.El q2.obj) => @hval._proof_1 q5 (q4 q9) :); have q12 := (@legal_auto _ _ _ q11 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q5) q2 :);
                          have q13 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q12 q7 :); have q14 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_score G κ C X Y R q2) q8) (fun i => hval (q4 i))
                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q10 q13) :); have q17 := (fun (q15 : NSA.Obj.El q2.obj) => @instSubHy._proof_1 ℕ instSubNat (q5 - 1) (hval (q4 q15)) :); have q18 := (@legal_auto _ _ _ q11
                          (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (q5 - 1)) q2 :); have q19 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q4 i)) q18
                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q10 q13) :); have q20 := (@Plot.app _ _ _ _ _ _ _ _ q14 (fun i => opp q5 (hval (q4 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q17 q19) :); have q22 := (fun
                          (q21 : NSA.Obj.El q2.obj) => mod_val (q4 q21) (succMod hn) :); have q23 := (@Plot.app _ _ _ _ _ _ _ _ q20 q22 (plot_proof q22) :); have q25 := (fun (q24 : NSA.Obj.El q2.obj) => opp_mod (succMod hn) (hval
                          (q4 q24)) :); have q26 := (@Plot.app _ _ _ _ _ _ _ _ q23 q25 (@plot_proof q2 _ q25) :); have q41 := (fun (q27 : NSA.Obj.El q2.obj) => have q40 := (fun (q28 : ShelfModel.Stage) => have q38 := (fun
                          (q29 : ShelfModel.Sample → Stack) (q30 : Rep q28 F q29) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Stack) (fixed Stack) _ F _ q29 (@Transfer.Prog.models_empty q28) q30 :); have q36 := (fun
                          (q31 : ShelfModel.Sample → ℕ) (q32 : Rep q28 (hval (q4 q27)) q31) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval (q4 q27)) _ q31 q33 q32 :); have q35 := (Transfer.Prog.fits _ (fun ρ =>
                          Sheet) (fun ρ => ρ.1.2 ρ.2) _ (fixed Sheet) _ q34 (@Transfer.tr_std q28 Type Sheet) :); (Transfer.doneBase q28 _ q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 Type ℕ) q36 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 Type Stack) q38 :) :); (Transfer.doneClose _ _ q40 :) :); have q43 := (@legal_auto _ _ _ q42 (Transfer.Prog.push PUnit.{1} (fun ρ => Stack)
                          (fixed Stack) Transfer.Prog.empty F) q2 :); have q44 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q4 i)) q43 (@Transfer.Prog.plot_read _ _ _ _ _ _ q10 q13) :); (@Plot.app _ _ _ _ _ _ _ _ q26
                          (fun i => layer F (hval (q4 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q41 q44) :) :);
                          (@plot_fun q1 (fun i => NSA.Obj.El q6) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn q6) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
                             (fun i i_1 => score R d (hval i_1) (opp q5 (hval i_1)) (q47 i_1 q48) (q50 i_1) (layer F
                             (hval i_1))) q46 :))) (lg := by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (legal_entry R I) (legal_auto n I)) (legal_auto d I)) (plot_proof fun i => hn)) (legal_auto (down n F s) I)) _ (fun i => nonneg ..) _ _ _ (by 
                                              (set_option backward.isDefEq.respectTransparency false in
                                               let q2 : (Hy ℝ) := hnatCast l
                                               let q3 := Scale.res G q2 - 1
                                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                               let q6 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val q3)
                                               let q7 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (Scale.res G q2)) (@Scale.R.val G 1)
                                               let q8 := Tropic.Step.zero q5
                                               let q9 := q2 - Scale.R.val (Scale.res G q2)
                                               let q10 := Tropic.Step.one q5
                                               let q11 := Tropic.Op.sub q5 q10 q2
                                               let q12 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q7) (Tropic.fork q5 2 (fun h => q8) fun h => q9))
                                                                                  (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q10) fun h => Scale.R.val (Scale.res G q2)) (Tropic.fork q5 6 (fun h => q11) fun h => q2)) }
                                               have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q12 2 q8 13 rfl rfl)
                                                 (Tropic.Op.subRow q5 q8 q7)
                                               have q14 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzNeg _ _ _ q13)
                                               have q15 := Tropic.Lin.ofGood _ _ false q6 true _ _ (Tropic.spot_intro q5 q12 2 q8 13 rfl rfl) rfl
                                               let q17 := Tropic.Step.two q5
                                               have q19 := Tropic.spot_intro q5 q12 5 (Scale.R.val (Scale.res G q2)) 13 rfl rfl
                                               have q20 := Tropic.Op.subRow q5 (Scale.R.val (Scale.res G q2)) q10
                                               have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 1 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q10 13 rfl rfl) _ _ q19 q20
                                               have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzPlus q5 q12 _ (@Tropic.Lin.radd q5 q12 q11 _ (@Tropic.spot_intro q5 q12 6 q11 13 rfl rfl) q2 _
                                                 (@Tropic.spot_intro q5 q12 7 q2 13 rfl rfl) q10 _ (Tropic.spot_intro q5 q12 4 q10 13 rfl rfl) (@Tropic.Op.subRow q5 q10 q2)) _ (@Tropic.Lin.radd q5 q12 q9 _
                                                 (Tropic.spot_intro q5 q12 3 q9 13 rfl rfl) _ _ q19 q2 _ (@Tropic.spot_intro q5 q12 7 q2 13 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
                                               have q23 := @Iff.mp (1 ≤ q2) (Tropic.Good q5 true true q11) (Tropic.Op.leSub q5 q10 q2) l1
                                               have q24 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q12 6 q11 13 rfl rfl) q23
                                               have q44 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q10 q9) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) hl)
                                               have q47 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))))) 13 rfl rfl
                                               have q54 := fun (q1 : ¬0 ≤ q3) => have q29 := (fun (q28 : Tropic.Good q5 true false q7) => q1 (@Iff.mpr _ _ (@RTrop.le G _ q3) q28) :); have q31 := (fun (q18 : ¬Tropic.Promo q5 true q7 q9) =>
                                                 have q25 := (Tropic.Lin.ofNotPromo q5 q12 q7 true q9 (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q5 q12 3 q9 13 rfl rfl) q18 :); have q26 := (Tropic.Lin.plus q5 q12 true q7
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q25 :); have q27 := (Tropic.Lin.plus _ _ _ _ _
                                                 (Tropic.Lin.ofZero _ _ true q7 _ q22) _ q26 :); (Tropic.Lin.finish q5 q12 true q7 false (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q5 q12 1 q7 13 rfl rfl) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))))) (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) q27 0 (@Tropic.checked q5 q12 _ 13 rfl rfl) q29 :) :);
                                                 have q32 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31) :); have q35 := (fun (q33 : Tropic.Good q5 false false q7) => have q34 := (@Iff.mpr _ (Tropic.Good q5 true false q7)
                                                 (@RTrop.le G 0 q3) (Tropic.Step.of_zero q5 q7 false q33) :); (q1 q34 :) :); have q40 := (fun (q37 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) (Scale.R.val q3)) =>
                                                 have q38 := (Tropic.Step.of_zero q5 q7 false (@Iff.mp _ _ (@Tropic.Op.eqZero q5 q7) q37) :); have q39 := (@Iff.mpr _ (Tropic.Good q5 true false q7) (@RTrop.le G 0 q3) q38 :); (q1 q39 :) :);
                                                 have q41 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q3) (Iff.mpr (@Iff.refl _) q40) :); have q43 := (fun (q36 : ¬Tropic.Cmp q5 (Scale.v G) q10 q6) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q6)
                                                 (@Iff.refl _) q41 (@Iff.mpr _ _ (@Iff.refl _) q36) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 4 q10 13 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 q6 13 rfl rfl)
                                                 (Classical.byContradiction q43) (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q49 := (fun (q16 : Tropic.Cmp q5 q17 q6 q7) =>
                                                 have q46 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.plus q5 q12 _ _ (@Tropic.Mag.weak q5 q12 _ q17 q7 _ (Tropic.spot_intro q5 q12 1 q7 13 rfl rfl) q9 _
                                                 (Tropic.spot_intro q5 q12 3 q9 13 rfl rfl) q32 q35 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q12 _ q17 q6 _ (Tropic.spot_intro q5 q12 0 q6 13 rfl rfl) q7 _
                                                 (Tropic.spot_intro q5 q12 1 q7 13 rfl rfl) q16 (@Tropic.Step.cmp_link q5 _ q10 q6 (Classical.byContradiction q43) (Tropic.Step.cmp_z _ _ _ _ q44)) (@Tropic.Mag.twoMark q5 _))) :);
                                                 have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 3 q9 13 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q10 13 rfl rfl) q44
                                                 (Tropic.Step.cmp_link _ q17 _ _ q32 q35) _ q46 q47 :); (Tropic.Mag.finish _ _ q48 :) :); have q50 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                 (Tropic.spot_intro q5 q12 1 q7 13 rfl rfl) q49 :); have q51 := (@Tropic.Lin.plus.{0} q5 q12 false q6 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q15 (Tropic.Pack.spot
                                                 (Nat.pow 13 1)) q50 :); have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) (Tropic.Step.cmp_z _ _ _ _ q44) :);
                                                 (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q14 _ q51) 0 (@Tropic.checked q5 q12 _ 13 rfl rfl) q52 :)
                                               exact Classical.byContradiction q54)) ?_
  intro i
  have hs := score_step h hd (mod_val i hn) (opp_mod hn (hval i))
    (layer F (hval i+1)) (layer F (hval i)) hl lp (R.entry d hn (down n F s) i)
    (fun t x ht hx => by
      rw [entry,image]
      obtain ⟨y,hy,hy'⟩ : ∃ y : HFin l ×ᵢ HFin w, hval (ifst y) = t ∧ hval (isnd y) = x := by
        (suffices q0 : ∀ (t : ℕ) {l : ℕ}, t < l → ∀ (x : ℕ) {n : ℕ} (i : Fin n), x ≤ i.val + (n - OfNat.ofNat (nat_lit 1) - i.val) → ∀ {w : ℕ}, n < w → ∃ (y : Fin l × Fin w), y.1.val = t ∧ y.2.val = x from (by
            set_option backward.isDefEq.respectTransparency false in
            have q21 := @instAddHy._proof_1 ℕ instAddNat (hval i) (opp n (hval i))
            have q26 := @instSubHy._proof_1 ℕ instSubNat (n - 1) (hval i)
            let q52 := ProdObj (HFin l) (HFin w)
            have q91 := fun (q1 : ShelfModel.Stage) => have q89 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2 (@Transfer.Prog.models_empty q1) q3 :);
              have q87 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 l q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ l _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
              have q86 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q84 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q9.stage x q11) => have q82 := (fun (q13 : ShelfModel.Sample → ℕ)
              (q14 : Rep q9.stage n q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q13 (@Transfer.Prog.models_empty q9.stage) q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :);
              have q81 := (fun (q17 : Reidx q9.stage) (q18 : (i : ShelfModel.Sample) → Fin (q13 (q17.run i))) (q19 : Rep q17.stage i q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ (fun i => q11 (q17.run i))
              (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q12 q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q13 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q14 q17) :);
              have q23 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q18 q22 q19 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
              (fixed ℕ) _ (hval i) _ (fun i => (q18 i).val) (@Transfer.Prog.models_empty q17.stage) q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q22 (@Transfer.tr_std q17.stage ℕ 1) :);
              have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat n 1) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n - 1) _ (fun i => q13 (q17.run i) - 1)
              (@Transfer.Prog.models_empty q17.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q18 i).val) q29 q24 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
              (opp n (hval i)) _ (fun i => q13 (q17.run i) - 1 - (q18 i).val) q25 (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q30) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i + opp n (hval i)) _ (fun i =>
              (q18 i).val + (q13 (q17.run i) - 1 - (q18 i).val)) q20 (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q31) :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q32 :); have q80 := (fun (q34 : Reidx q17.stage)
              (q35 : ∀ (i : ShelfModel.Sample), q11 (q17.run (q34.run i)) ≤ (q18 (q34.run i)).val + (q13 (q17.run (q34.run i)) - 1 - (q18 (q34.run i)).val)) => have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i =>
              q13 (q17.run (q34.run i))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q14 q17) q34) :); have q78 := (fun (q36 : ShelfModel.Sample → ℕ) (q37 : Rep q34.stage w q36) => have q39 := (Transfer.Prog.models_push _
              (fun ρ => ℕ) (fixed ℕ) _ w _ q36 q38 q37 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q39 :); have q77 := (fun (q41 : Reidx q34.stage) (q42 : ∀ (i : ShelfModel.Sample), q13 (q17.run (q34.run
              (q41.run i))) < q36 (q41.run i)) => have q43 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q17) q34) q41 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ l _ (fun i => q4 (q9.run (q17.run (q34.run
              (q41.run i))))) (@Transfer.Prog.models_empty q41.stage) q43 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
              (HFin l) _ (fun i => Fin (q4 (q9.run (q17.run (q34.run (q41.run i)))))) (@Transfer.Prog.models_empty q41.stage) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ w _ (fun i => q36 (q41.run i))
              (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q37 q41) :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
              (HFin w) _ (fun i => Fin (q36 (q41.run i))) q46 q48 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q49 :); have q63 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q17) q34) q41 :);
              have q69 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q17) q34) q41 :); have q71 := (fun (q51 : NSA.Obj.El q52) (q53 : Reidx q41.stage) (q54 : (i : ShelfModel.Sample) → Fin (q4 (q9.run (q17.run (q34.run (q41.run
              (q53.run i)))))) × Fin (q36 (q41.run (q53.run i)))) (q55 : Rep q53.stage q51 q54) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin l) _ (fun i => Fin (q4 (q9.run (q17.run (q34.run
              (q41.run (q53.run i))))))) (@Transfer.Prog.models_empty q53.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ l _ _ (@Transfer.Prog.models_empty q53.stage)
              (@Rep.reidx _ _ _ l _ q43 q53))) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin w) _ (fun i => Fin (q36 (q41.run (q53.run i)))) q56 (@Transfer.Prog.rep_readType _ _ _ _ _
              (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ w _ _ (@Transfer.Prog.models_empty q53.stage) (@Rep.reidx _ _ _ w _ (Rep.reidx q37 q41) q53))) :); have q58 := (Transfer.Prog.models_push _ (fun ρ =>
              ρ.1.2 × ρ.2) q52 _ q51 _ q54 q57 q55 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 (HFin l) (HFin w) q51) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ l _ (fun i => q4 (q9.run
              (q17.run (q34.run (q41.run (q53.run i)))))) (@Transfer.Prog.models_empty q53.stage) (@Rep.reidx _ _ _ l _ q43 q53) :); have q61 := (@Transfer.Prog.models_push q53.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin l)
              (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty l) (ifst q51) (fun i => ⟨PUnit.unit, q4 (q9.run (q17.run (q34.run (q41.run (q53.run i)))))⟩) (fun i => (q54 i).1) q60 q59 :);
              have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 l (ifst q51)) _ q61 :); have q64 := (Transfer.tr_eq _ _ (hval (ifst q51)) _ _ _ q62 (Rep.reidx q63 q53) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
              (fixed ℕ) _ w _ (fun i => q36 (q41.run (q53.run i))) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx (Rep.reidx q37 q41) q53) :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 (HFin l)
              (HFin w) q51) _ q58 :); have q67 := (@Transfer.Prog.models_push q53.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin w) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty w) (isnd q51) (fun i =>
              ⟨PUnit.unit, q36 (q41.run (q53.run i))⟩) (fun i => (q54 i).2) q65 q66 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 w (isnd q51)) _ q67 :); have q70 := (Transfer.tr_eq _ _ (hval (isnd q51)) _ _ _ q68
              (Rep.reidx q69 q53) :); (Transfer.tr_and _ _ _ _ q64 q70 :) :); have q72 := (@Transfer.tr_ex q41.stage q52 (fun i => Fin (q4 (q9.run (q17.run (q34.run (q41.run i))))) × Fin (q36 (q41.run i))) (fun y => hval (ifst y) = t ∧ hval
              (isnd y) = x) (fun i y => y.1.val = q2 (q9.run (q17.run (q34.run (q41.run i)))) ∧ y.2.val = q11 (q17.run (q34.run (q41.run i)))) q50 q71 :); have q75 := (fun (q73 : ShelfModel.Sample) => q0 _ (q10 (q17.run (q34.run
              (q41.run q73)))) _ _ (q35 (q41.run q73)) (q42 q73) :); (Transfer.doneBase q41.stage _ (Transfer.finish _ _ q72 q75) :) :); (Transfer.dischargeProof _ _ _ nw _ q40 q77 :) :); (Transfer.dischargeFixed _ _ _ _ _
              (@Transfer.tr_std q34.stage Type ℕ) q78 :) :); (Transfer.dischargeProof _ _ _ hx _ q33 q80 :) :); (Transfer.discharge _ _ (HFin n) _ _ q16 q81 :) :); (Transfer.dischargeFixed _ _ _ _ _
              (@Transfer.tr_std q9.stage Type ℕ) q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q84 :) :); (Transfer.dischargeProof _ _ _ ht _ q8 q86 :) :); (Transfer.dischargeFixed _ _ _ _ _
              (@Transfer.tr_std q1 Type ℕ) q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q89 :)
            exact Transfer.doneClose _ _ q91); rename_i qc2 qc1 qc0; clear n w l total_down hn hw nw hl lp qc2 qc1 qc0 this ne packed f lf v lv max s image l1 i t x ht hx; intro t l ht x n i hx w nw)
        exact ⟨(⟨_,ht⟩,⟨_,by omega⟩),rfl,rfl⟩
      subst t x
      exact max i y)

  have sz : G.res (hval i) + G.res (opp n (hval i)) + 1 = G.res n := by
    have : (hval i : ℝˢ) + (opp n (hval i)) + 1 = n := by
      (suffices q0 : ∀ {n : ℕ} (i : Fin n), HAdd.hAdd (α := ℝ) (Nat.cast i.val) (Nat.cast (n - OfNat.ofNat (nat_lit 1) - i.val)) + OfNat.ofNat (nat_lit 1) = Nat.cast n from (by
          set_option backward.isDefEq.respectTransparency false in
          let q9 : (Hy ℝ) := hnatCast (opp n (hval i))
          let q10 := hnatCast (hval i) + q9
          have q11 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast (hval i)) q9
          have q18 := @hnatCast._proof_1 ℝ Real.instNatCast (opp n (hval i))
          have q19 := @instSubHy._proof_1 ℕ instSubNat (n - 1) (hval i)
          have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q33 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i))) (q8 : Rep q6.stage i q7) => have q12 := (Transfer.Prog.models_push _
            (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q7 q12 q8 :);
            have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 i).val) (@Transfer.Prog.models_empty q6.stage) q14 :);
            have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hval i)) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hval i)) _ (fun i => Nat.cast (q7 i).val)
            (@Transfer.Prog.models_empty q6.stage) q16 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q12 (@Transfer.tr_std q6.stage ℕ 1) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
            (@instSubHy._proof_1 ℕ instSubNat n 1) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n - 1) _ (fun i => q2 (q6.run i) - 1) (@Transfer.Prog.models_empty q6.stage) q21 :);
            have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 i).val) q22 q14 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (opp n (hval i)) _ (fun i => q2
            (q6.run i) - 1 - (q7 i).val) (@Transfer.Prog.models_empty q6.stage) (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q23) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q9 _ (fun i => Nat.cast (q2
            (q6.run i) - 1 - (q7 i).val)) q17 (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q24) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q10 _ (fun i => Nat.cast (q7 i).val + Nat.cast (q2
            (q6.run i) - 1 - (q7 i).val)) (@Transfer.Prog.models_empty q6.stage) (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q25) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q26
            (@Transfer.tr_std q6.stage ℝ 1) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q10 1) _ q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
            (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q12 :); have q31 := (fun (q30 : ShelfModel.Sample) => @q0 (q2 (q6.run q30)) (q7 q30) :); have q32 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ (hnatCast n) _ _ q28 q29) q31 :);
            (Transfer.doneBase q6.stage _ q32 :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :)
          exact Transfer.doneClose _ _ q36); rename_i qc2 qc1 _; clear n total_down hn nw qc2 qc1 packed f lf v lv max image i hs; intro n i); norm_cast; omega
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hnatCast (hval i)
     let q3 : (Hy ℝ) := hnatCast (opp n (hval i))
     let q4 := Scale.res G q2 + Scale.res G q3
     let q5 := q4 + 1
     let q6 : (Hy ℝ) := hnatCast n
     have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
     let q10 := Tropic.Step.two q9
     let q11 := Scale.R.val (Scale.res G q6)
     let q12 := @Tropic.Op.sub q9 (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q4) (@Scale.R.val G 1)) q11
     let q13 := Tropic.Step.one q9
     let q14 := Scale.R.val (Scale.res G q2)
     let q15 := Scale.R.val (Scale.res G q3)
     let q16 := q14 + q15
     let q17 := q2 + q3
     let q18 := q17 + 1
     let q19 := Tropic.Op.sub q9 q18 q6
     let q20 := q2 - q14
     let q21 := q3 - q15
     let q22 := @Tropic.Basis.mk q9 33 (@Tropic.fork q9 7 (@Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q6 - q11) fun h => q13) (Tropic.fork q9 2 (fun h => q12) fun h => q14)) (@Tropic.fork q9 5 (Tropic.fork q9 4
       (fun h => q15) fun h => q16) (@Tropic.fork q9 6 (fun (x60 : ℕ) => @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q4) (@Scale.R.val G 1)) (fun h => q11)))) (Tropic.fork q9 11
       (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q2) fun h => q3) (Tropic.fork q9 10 (fun h => q17) fun h => q18)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => q19) fun h => q6) (Tropic.fork q9 14 (fun h => q20) fun h => q21))))
     have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q22 3 q14 33 rfl rfl) _ _ (Tropic.spot_intro q9 q22 4 q15 33 rfl rfl) _ _ (Tropic.spot_intro q9 q22 5 q16 33 rfl rfl) (@Eq.refl (Hy ℝ) q16)
     have q24 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q9 q22 q16 _ (Tropic.spot_intro q9 q22 5 q16 33 rfl rfl) q13 _ (@Tropic.spot_intro q9 q22 1 q13 33 rfl rfl) _ _ (@Tropic.spot_intro q9 q22 6 _ 33 rfl rfl) rfl)
     have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q23) _ q24
     have q26 := Tropic.Lin.rzPlus _ _ _ q25 _ (@Tropic.Lin.rzPlus q9 q22 _ (@Tropic.Lin.radd q9 q22 q12 _ (@Tropic.spot_intro q9 q22 2 q12 33 rfl rfl) q11 _ (@Tropic.spot_intro q9 q22 7 q11 33 rfl rfl) _ _
       (@Tropic.spot_intro q9 q22 6 _ 33 rfl rfl) (@Tropic.Op.subRow q9 _ q11)) _ (@Tropic.Lin.radd q9 q22 q2 _ (@Tropic.spot_intro q9 q22 8 q2 33 rfl rfl) q3 _ (@Tropic.spot_intro q9 q22 9 q3 33 rfl rfl) q17 _
       (@Tropic.spot_intro q9 q22 10 q17 33 rfl rfl) rfl))
     have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q22 10 q17 33 rfl rfl) _ _ (Tropic.spot_intro q9 q22 1 q13 33 rfl rfl) _ _ (Tropic.spot_intro q9 q22 11 q18 33 rfl rfl) (@Eq.refl (Hy ℝ) q18)
     have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q22 12 q19 33 rfl rfl) _ _ (Tropic.spot_intro q9 q22 13 q6 33 rfl rfl) _ _ (Tropic.spot_intro q9 q22 11 q18 33 rfl rfl) (Tropic.Op.subRow q9 q18 q6)
     have q29 := Tropic.Lin.rzPlus _ _ _ q27 _ (Tropic.Lin.rzNeg _ _ _ q28)
     have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q22 14 q20 33 rfl rfl) _ _ (Tropic.spot_intro q9 q22 3 q14 33 rfl rfl) _ _ (Tropic.spot_intro q9 q22 8 q2 33 rfl rfl) (Tropic.Op.subRow q9 q2 q14)
     have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q22 15 q21 33 rfl rfl) _ _ (Tropic.spot_intro q9 q22 4 q15 33 rfl rfl) _ _ (Tropic.spot_intro q9 q22 9 q3 33 rfl rfl) (Tropic.Op.subRow q9 q3 q15)
     have q32 := Tropic.Lin.rzPlus _ _ _ q31 _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 _ _ (@Tropic.spot_intro q9 q22 0 _ 33 rfl rfl) q11 _ (@Tropic.spot_intro q9 q22 7 q11 33 rfl rfl) q6 _
       (Tropic.spot_intro q9 q22 13 q6 33 rfl rfl) (@Tropic.Op.subRow q9 q6 q11)))
     have q33 := Tropic.Lin.rzPlus _ _ _ q29 _ (Tropic.Lin.rzPlus _ _ _ q30 _ q32)
     have q34 := Tropic.Lin.ofZero _ _ false q12 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q33)
     have q35 := @Iff.mp _ (Tropic.Good q9 false false q19) (Tropic.Op.eqSub q9 q18 q6) this
     have q36 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q9 q22 12 q19 33 rfl rfl) q35
     have q37 := Tropic.Lin.plus q9 q22 false q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot
       (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 33 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))))))))) q34 (Tropic.Pack.spot (Nat.pow 33 12)) q36
     let q44 := Scale.R.val q5
     have q49 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q13 q21) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (@opp_mod G n hn _))
     have q66 := fun (q1 : ¬q5 = Scale.res G q6) => have q41 := (fun (q39 : Tropic.Good q9 false false q12) => q1 (@Iff.mpr _ _ (@RTrop.eq G q5 _) (@Iff.mpr _ _ (@Tropic.Op.eqSub q9 _ q11) q39)) :); have q45 := (fun (q43 : q44 = q11) => q1
       (@Iff.mpr _ _ (@RTrop.eq G q5 _) q43) :); have q46 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q5 (Scale.res G q6)) (Iff.mpr (@Iff.refl _) q45) :); have q48 := (fun (q42 : ¬Tropic.Cmp q9 (Scale.v G) q13 q12) => @Iff.mp _ (¬¬Grow
       (Scale.v G) 1 (q44 - q11)) (@Iff.refl _) q46 (@Iff.mpr _ _ (@Iff.refl _) q42) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q22 1 q13 33 rfl rfl) _ _ (Tropic.spot_intro q9 q22 2 q12 33 rfl rfl)
       (Classical.byContradiction q48) (Tropic.Step.cmp_z _ _ _ _ q49) (Tropic.Mag.rootMark q9 (Scale.v G)) :); have q53 := (fun (q38 : Tropic.Cmp q9 q10 q12 q20) => have q51 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q9 q22 2 q12 33 rfl rfl) _ _ (Tropic.spot_intro q9 q22 14 q20 33 rfl rfl) q38 q41 (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q9 q22 14 q20 33 rfl rfl) _ _ (Tropic.spot_intro q9 q22 1 q13 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (@mod_val G n i hn))) (Tropic.Step.cmp_link _ _ _ _ q38 q41) _
       (Tropic.Mag.plus _ _ _ _ q50 _ q51) (@Tropic.checked q9 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q52 :) :); have q54 := (Tropic.Lin.ofSmall q9 q22 false q12 true q20 (Tropic.Pack.spot (Nat.pow 33 14))
       (Tropic.spot_intro q9 q22 14 q20 33 rfl rfl) q53 :); have q57 := (fun (q55 : Tropic.Cmp q9 q10 q12 q21) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q9 q22 _ _ q21 _ (Tropic.spot_intro q9 q22 15 q21 33 rfl rfl) q13 _
       (Tropic.spot_intro q9 q22 1 q13 33 rfl rfl) q49 (@Tropic.Step.cmp_link q9 q10 q12 q21 q55 q41) _ (@Tropic.Mag.plus q9 q22 _ _ q50 _ (@Tropic.Mag.weak q9 q22 _ q10 q12 _ (Tropic.spot_intro q9 q22 2 q12 33 rfl rfl) q21 _
       (Tropic.spot_intro q9 q22 15 q21 33 rfl rfl) q55 q41 (Tropic.Mag.twoMark q9 (Scale.v G)))) (@Tropic.checked q9 q22 _ 33 rfl rfl)) :); have q58 := (Tropic.Lin.ofSmall q9 q22 false q12 true q21 (Tropic.Pack.spot (Nat.pow 33 15))
       (Tropic.spot_intro q9 q22 15 q21 33 rfl rfl) q57 :); have q63 := (fun (q7 : ¬Tropic.Cmp q9 q10 q12 (q6 - q11)) => have q59 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q22 0 (q6 - q11) 33 rfl rfl) q7 :);
       have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15))) q58 (Tropic.Pack.spot (Nat.pow 33 0)) q59 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 33 14))) q54 _ q60 :); (Tropic.Lin.finish q9 q22 false q12 false (Tropic.Pack.spot (Nat.pow 33 2)) (@Tropic.spot_intro q9 _ 2 q12 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2))
       (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 33 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15))
       (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 33 13))))))))) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15)))
       (Tropic.Pack.spot (Nat.pow 33 0))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q61) 0 (@Tropic.checked q9 q22 _ 33 rfl rfl) q41 :) :); have q64 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q63) q41 :);
       have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q6) hn)) q64 _
       (@Tropic.Mag.plus q9 q22 _ _ q50 _ (@Tropic.Mag.weak q9 q22 _ q10 q12 _ (Tropic.spot_intro q9 q22 2 q12 33 rfl rfl) _ _ (Tropic.spot_intro q9 q22 0 (q6 - q11) 33 rfl rfl) (Classical.byContradiction q63) q41 (Tropic.Mag.twoMark q9
       (Scale.v G)))) (@Tropic.checked q9 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q65 :)
     exact Classical.byContradiction q66)
  rw [sz, ← mul_assoc] at hs
  rw [show G.res n - 1 - G.res (hval i) = G.res (opp n (hval i)) by linear_combination -sz]
  refine le_trans (le_of_eq ?_) hs
  congr 1
  congr 1
  · congr 1
    exact score_congr (high_val i)
      (by rw [high_val]; (suffices q0 : ∀ {n : ℕ} (i : Fin n), n + 1 - 1 - (i.val + 1) = n - 1 - i.val from (by
                             set_option backward.isDefEq.respectTransparency false in
                             let q9 := n + 1
                             have q10 := @instSubHy._proof_1 ℕ instSubNat (q9 - 1) (hval i + 1)
                             have q24 := @instSubHy._proof_1 ℕ instSubNat (n - 1) (hval i)
                             have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                               (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q32 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i)))
                               (q8 : Rep q6.stage i q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :);
                               have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q6.stage ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
                               (@instAddHy._proof_1 ℕ instAddNat n 1) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q2 (q6.run i) + 1) (@Transfer.Prog.models_empty q6.stage) q13 :);
                               have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q14 (@Transfer.tr_std q6.stage ℕ 1) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
                               (@instSubHy._proof_1 ℕ instSubNat q9 1) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q9 - 1) _ (fun i => q2 (q6.run i) + 1 - 1) (@Transfer.Prog.models_empty q6.stage) q16 :);
                               have q18 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q7 q11 q8 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q18 :); have q20 := (Transfer.Prog.models_push _
                               (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 i).val) (@Transfer.Prog.models_empty q6.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q20
                               (@Transfer.tr_std q6.stage ℕ 1) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval i) 1) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                               (hval i + 1) _ (fun i => (q7 i).val + 1) q17 q22 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat n 1) _ q12 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                               (fixed ℕ) _ (n - 1) _ (fun i => q2 (q6.run i) - 1) (@Transfer.Prog.models_empty q6.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 i).val) q26 q19 :);
                               have q28 := (Transfer.tr_eq _ _ (opp q9 (hval i + 1)) (opp n (hval i)) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q23) (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q27) :); have q30 := (fun
                               (q29 : ShelfModel.Sample) => @q0 (q2 (q6.run q29)) (q7 q29) :); (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q28 q30) :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q32 :) :);
                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q33 :)
                             exact Transfer.doneClose _ _ q35); rename_i qc2 qc1 _; clear n total_down hn nw qc2 qc1 packed f lf v lv max image i hs sz; intro n i); omega)
      (by rw [high_val])
  · congr 1
    exact score_congr (low_val i)
      (by rw [low_val]; (suffices q0 : ∀ {n : ℕ} (i : Fin n), n + 1 - 1 - i.val = n - 1 - i.val + 1 from (by
                            set_option backward.isDefEq.respectTransparency false in
                            let q9 := n + 1
                            have q10 := @instSubHy._proof_1 ℕ instSubNat (q9 - 1) (hval i)
                            have q21 := @instAddHy._proof_1 ℕ instAddNat (opp n (hval i)) 1
                            have q22 := @instSubHy._proof_1 ℕ instSubNat (n - 1) (hval i)
                            have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                              (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q32 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i)))
                              (q8 : Rep q6.stage i q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :);
                              have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q6.stage ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
                              (@instAddHy._proof_1 ℕ instAddNat n 1) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q2 (q6.run i) + 1) (@Transfer.Prog.models_empty q6.stage) q13 :);
                              have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q14 (@Transfer.tr_std q6.stage ℕ 1) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
                              (@instSubHy._proof_1 ℕ instSubNat q9 1) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q9 - 1) _ (fun i => q2 (q6.run i) + 1 - 1) (@Transfer.Prog.models_empty q6.stage) q16 :);
                              have q18 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q7 q11 q8 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q18 :); have q20 := (Transfer.Prog.models_push _
                              (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 i).val) q17 q19 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat n 1) _ q12 :); have q24 := (Transfer.Prog.models_push _
                              (fun ρ => ℕ) (fixed ℕ) _ (n - 1) _ (fun i => q2 (q6.run i) - 1) (@Transfer.Prog.models_empty q6.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i =>
                              (q7 i).val) q24 q19 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (opp n (hval i)) _ (fun i => q2 (q6.run i) - 1 - (q7 i).val) (@Transfer.Prog.models_empty q6.stage)
                              (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q25) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q26 (@Transfer.tr_std q6.stage ℕ 1) :); have q28 := (Transfer.tr_eq _ _
                              (opp q9 (hval i)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q20) (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q27) :); have q30 := (fun (q29 : ShelfModel.Sample) => @q0 (q2 (q6.run q29)) (q7 q29) :);
                              (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q28 q30) :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q33 :)
                            exact Transfer.doneClose _ _ q35); rename_i qc2 qc1 _; clear n total_down hn nw qc2 qc1 packed f lf v lv max image i hs sz; intro n i); omega)
      (by rw [low_val])

def monoStack (A : Hy Letter) : Hy Stack := Transfer.Prog.read ((_ : PUnit.{1}) × Letter) (fun ρ => ℕ → ℕ → ℕ → Letter) (fun ρ x x_1 x_2 => (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Letter) (fixed Letter) Transfer.Prog.empty A)
  (fixed Stack) (by
                                                (set_option backward.isDefEq.respectTransparency false in
                                                 have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Letter) (q3 : Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Letter)
                                                   (fixed Letter) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ → ℕ → ℕ → Letter) (fun ρ x x_1 x_2 => ρ.2) _ (fixed Stack) _ q4
                                                   (@Transfer.tr_std q1 Type Stack) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Letter) q6 :)
                                                 exact Transfer.doneClose _ _ q8))

lemma total_init (A : Hy Letter) (hn : G.Mod n) (nh : 3 ≤ n) :
    (R.read d A).rank ≤ R.total d n hn (monoStack A) := by
  have := Scale.small_hFin hn
  obtain ⟨i,r,c⟩ :
      ∃ i : HFin n, Nonempty (HFin (hval i)) ∧ Nonempty (HFin (opp n (hval i))) := by
    (suffices q0 : ∀ {n : ℕ}, Nat.cast (nat_lit 3) ≤ n → ∃ (i : Fin n), Nonempty (Fin i.val) ∧ Nonempty (Fin (n - OfNat.ofNat (nat_lit 1) - i.val)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
        have q36 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 3 _ (fun i => Nat.cast 3) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 3)) :); have q34 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q6 :); have q33 := (fun
          (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), Nat.cast 3 ≤ q2 (q8.run i)) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage)
          (Rep.reidx q3 q8) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q29 := (fun (q12 : NSA.Obj.El (HFin n)) (q13 : Reidx q8.stage) (q14 : (i : ShelfModel.Sample) → Fin (q2 (q8.run (q13.run i))))
          (q15 : Rep q13.stage q12 q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q8.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q8) q13) :);
          have q17 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ q12 _ q14 q16 q15 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n q12) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ (hval q12) _ (fun i => (q14 i).val) (@Transfer.Prog.models_empty q13.stage) q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :); have q21 := (@instSubHy._proof_1 ℕ instSubNat (n - 1)
          (hval q12) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat n 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q16 (@Transfer.tr_std _ ℕ _)) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ (n - 1) _ (fun i => q2 (q8.run (q13.run i)) - 1) (@Transfer.Prog.models_empty q13.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q12) _ (fun i => (q14 i).val) q23 q18 :);
          have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (opp n (hval q12)) _ (fun i => q2 (q8.run (q13.run i)) - 1 - (q14 i).val) (@Transfer.Prog.models_empty q13.stage) (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q24) :);
          have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q25 :); have q27 := (Transfer.tr_nonempty (HFin (opp n (hval q12))) _ q26 :); (Transfer.tr_and _ _ _ _ (Transfer.tr_nonempty (HFin (hval q12)) _ q20) q27 :) :);
          have q30 := (@Transfer.tr_ex q8.stage (HFin n) (fun i => Fin (q2 (q8.run i))) (fun i => Nonempty (NSA.Obj.El (HFin (hval i))) ∧ Nonempty (NSA.Obj.El (HFin (opp n (hval i))))) (fun i i_1 => Nonempty (Fin i_1.val) ∧ Nonempty (Fin
          (q2 (q8.run i) - 1 - i_1.val))) q11 q29 :); have q32 := (Transfer.finish _ _ q30 (fun (q31 : ShelfModel.Sample) => q0 (q9 q31)) :); (Transfer.doneBase q8.stage _ q32 :) :); (Transfer.dischargeProof _ _ _ nh _ q7 q33 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :)
        exact Transfer.doneClose _ _ q36); clear n total_init hn nh this; intro n nh)
    push_cast at nh
    exact ⟨⟨1,by omega⟩, inferInstance, ⟨⟨0,by simp; omega⟩⟩⟩
  dsimp only [total]
  refine le_trans ?_ (Scale.single_le_sum (by (set_option backward.isDefEq.respectTransparency false in
                                               have q9 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                                               have q40 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Stack)))
                                               have q45 := @mod_val G n
                                               have q47 := fun (q46 : NSA.Obj.El (HFin n)) => opp_mod hn (hval q46)
                                               exact fun (q1 : Probe) => have q44 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (HFin n)) (q5 : Plot q4) => have q6 := (@legal_auto _ _ _
                                                 (NSA.instAllLegalEl (fixed ℕ)) d q2 :); have q8 := (fun (q7 : NSA.Obj.El q2.obj) => @hval._proof_1 n (q4 q7) :); have q10 := (@legal_auto _ _ _ q9 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                 (fixed ℕ) Transfer.Prog.empty n) q2 :); have q11 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q10 q5 :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_score G κ C X Y R q2) q6)
                                                 (fun i => hval (q4 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q8 q11) :); have q15 := (fun (q13 : NSA.Obj.El q2.obj) => @instSubHy._proof_1 ℕ instSubNat (n - 1) (hval (q4 q13)) :);
                                                 have q16 := (@legal_auto _ _ _ q9 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (n - 1)) q2 :); have q17 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i =>
                                                 hval (q4 i)) q16 (@Transfer.Prog.plot_read _ _ _ _ _ _ q8 q11) :); have q18 := (@Plot.app _ _ _ _ _ _ _ _ q12 (fun i => opp n (hval (q4 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q15 q17) :);
                                                 have q20 := (fun (q19 : NSA.Obj.El q2.obj) => mod_val (q4 q19) hn :); have q21 := (@Plot.app _ _ _ _ _ _ _ _ q18 q20 (plot_proof q20) :); have q23 := (fun (q22 : NSA.Obj.El q2.obj) =>
                                                 opp_mod hn (hval (q4 q22)) :); have q24 := (@Plot.app _ _ _ _ _ _ _ _ q21 q23 (@plot_proof q2 _ q23) :); have q39 := (fun (q25 : NSA.Obj.El q2.obj) => have q38 := (fun
                                                 (q26 : ShelfModel.Stage) => have q36 := (fun (q27 : ShelfModel.Sample → Stack) (q28 : Rep q26 (monoStack A) q27) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Stack) (fixed Stack) _
                                                 (monoStack A) _ q27 (@Transfer.Prog.models_empty q26) q28 :); have q34 := (fun (q29 : ShelfModel.Sample → ℕ) (q30 : Rep q26 (hval (q4 q25)) q29) => have q32 := (Transfer.Prog.models_push _
                                                 (fun ρ => ℕ) (fixed ℕ) _ (hval (q4 q25)) _ q29 q31 q30 :); have q33 := (Transfer.Prog.fits _ (fun ρ => Sheet) (fun ρ => ρ.1.2 ρ.2) _ (fixed Sheet) _ q32 (@Transfer.tr_std q26 Type Sheet) :);
                                                 (Transfer.doneBase q26 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type ℕ) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type Stack) q36 :) :);
                                                 (Transfer.doneClose _ _ q38 :) :); have q41 := (@legal_auto _ _ _ q40 (Transfer.Prog.push PUnit.{1} (fun ρ => Stack) (fixed Stack) Transfer.Prog.empty (monoStack A)) q2 :);
                                                 have q42 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q4 i)) q41 (@Transfer.Prog.plot_read _ _ _ _ _ _ q8 q11) :); (@Plot.app _ _ _ _ _ _ _ _ q24 (fun i => layer
                                                 (monoStack A) (hval (q4 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q39 q42) :) :);
                                                 (@plot_fun q1 (fun i => NSA.Obj.El (HFin n)) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn (HFin n)) (fun i x =>
                                                    Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => score R d (hval j) (opp n (hval j)) (q45 j hn) (q47 j) (layer (monoStack A) (hval j))) q44 :))) (fun j => nonneg ..) i)
  have := Scale.small_hFin (mod_val i hn)
  have := Scale.small_hFin (opp_mod hn (hval i))
  obtain ⟨a⟩ := r
  obtain ⟨b⟩ := c
  have e := rank_entry (R.block d _ _ (layer (monoStack A) (hval i))) a b
  rw [block_entry, show letter _ _ _ = A by (suffices q0 : ∀ (A : Letter) {n : ℕ} (i : Fin n) (a : Fin i.val) (b : Fin (n - 1 - i.val)), (fun x x_1 x_2 => A) i.val a.val b.val = A from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                have q19 := @instSubHy._proof_1 ℕ instSubNat (n - 1) (hval i)
                                                let q24 := opp n (hval i)
                                                let q30 := layer (monoStack A) (hval i)
                                                have q43 := fun (q31 : ShelfModel.Stage) => have q41 := (fun (q32 : ShelfModel.Sample → Stack) (q33 : Rep q31 (monoStack A) q32) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Stack)
                                                  (fixed Stack) _ (monoStack A) _ q32 (@Transfer.Prog.models_empty q31) q33 :); have q39 := (fun (q34 : ShelfModel.Sample → ℕ) (q35 : Rep q31 (hval i) q34) =>
                                                  have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ q34 q36 q35 :); have q38 := (Transfer.Prog.fits _ (fun ρ => Sheet) (fun ρ => ρ.1.2 ρ.2) _ (fixed Sheet) _ q37
                                                  (@Transfer.tr_std q31 Type Sheet) :); (Transfer.doneBase q31 _ q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q39 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type Stack) q41 :)
                                                have q51 := fun (q44 : ShelfModel.Stage) => have q49 := (fun (q45 : ShelfModel.Sample → Letter) (q46 : Rep q44 A q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Letter)
                                                  (fixed Letter) _ A _ q45 (@Transfer.Prog.models_empty q44) q46 :); have q48 := (Transfer.Prog.fits _ (fun ρ => ℕ → ℕ → ℕ → Letter) (fun ρ x x_1 x_2 => ρ.2) _ (fixed Stack) _ q47
                                                  (@Transfer.tr_std q44 Type Stack) :); (Transfer.doneBase q44 _ q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 Type Letter) q49 :)
                                                have q83 := fun (q1 : ShelfModel.Stage) => have q81 := (fun (q2 : ShelfModel.Sample → Letter) (q3 : Rep q1 A q2) => have q79 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) =>
                                                  have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :);
                                                  have q78 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Fin (q4 (q8.run i))) (q10 : Rep q8.stage i q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _
                                                  (fun i => q4 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q5 q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q9 q11 q10 :);
                                                  have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q9 i).val)
                                                  (@Transfer.Prog.models_empty q8.stage) q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q76 := (fun (q16 : Reidx q8.stage)
                                                  (q17 : (i : ShelfModel.Sample) → Fin (q9 (q16.run i)).val) (q18 : Rep q16.stage a q17) => have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat n 1) _
                                                  (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q16.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx q5 q8) q16))
                                                  (@Transfer.tr_std _ ℕ _)) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n - 1) _ (fun i => q4 (q8.run (q16.run i)) - 1)
                                                  (@Transfer.Prog.models_empty q16.stage) q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ (@Transfer.Prog.models_push _
                                                  (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q16.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx q5 q8) q16)) (@Rep.reidx _ _ _ i q9 q10 q16)) :); have q23 := (Transfer.Prog.models_push _
                                                  (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q9 (q16.run i)).val) q21 q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q24 _ (fun i => q4 (q8.run
                                                  (q16.run i)) - 1 - (q9 (q16.run i)).val) (@Transfer.Prog.models_empty q16.stage) (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q23) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                  Fin ρ.2) _ _ q25 :); have q75 := (fun (q27 : Reidx q16.stage) (q28 : (i : ShelfModel.Sample) → Fin (q4 (q8.run (q16.run (q27.run i))) - 1 - (q9 (q16.run (q27.run i))).val))
                                                  (q29 : Rep q27.stage b q28) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Letter) (fixed Letter) _ A _ (fun i => q2 (q8.run (q16.run (q27.run i))))
                                                  (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q16) q27) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q51) _ q52 :);
                                                  have q54 := (Transfer.Prog.models_push _ (fun ρ => Stack) (fixed Stack) _ (monoStack A) _ (fun i x x_1 x_2 => q2 (q8.run (q16.run (q27.run i))))
                                                  (@Transfer.Prog.models_empty q27.stage) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q8.run (q16.run (q27.run i))))
                                                  (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q8) q16) q27) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ (fun i => q9 (q16.run
                                                  (q27.run i))) q55 (Rep.reidx (Rep.reidx q10 q16) q27) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                  (fixed ℕ) _ (hval i) _ (fun i => (q9 (q16.run (q27.run i))).val) q54 q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q43) _ q58 :);
                                                  have q60 := (Transfer.Prog.models_push _ (fun ρ => Sheet) (fixed Sheet) _ q30 _ (fun i x x_1 => q2 (q8.run (q16.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) q59 :);
                                                  have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (hval i) a) _ (@Transfer.Prog.models_push _ _ _ _ _ a _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                  (@Transfer.Prog.models_empty q27.stage) q57) (@Rep.reidx _ _ _ a q17 q18 q27)) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval a) _ (fun i => (q17
                                                  (q27.run i)).val) q60 q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n - 1) _ (fun i => q4 (q8.run (q16.run (q27.run i))) - 1)
                                                  (@Transfer.Prog.models_empty q27.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat n 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q55
                                                  (@Transfer.tr_std _ ℕ _))) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q9 (q16.run (q27.run i))).val) q63 q57 :);
                                                  have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q24 _ (fun i => q4 (q8.run (q16.run (q27.run i))) - 1 - (q9 (q16.run (q27.run i))).val)
                                                  (@Transfer.Prog.models_empty q27.stage) (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q64) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q24) _ b _ q28 q65 q29 :);
                                                  have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q24 b) _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval b) _ (fun i => (q28 i).val) q62 q67 :);
                                                  have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (letter._proof_1 q30 (hval a) (hval b)) _ q68 :); have q70 := (Transfer.tr_eq _ _ (letter q30 (hval a) (hval b)) _ _ _ q69 (Rep.reidx (Rep.reidx
                                                  (Rep.reidx q3 q8) q16) q27) :); have q73 := (fun (q71 : ShelfModel.Sample) => @q0 (q2 (q8.run (q16.run (q27.run q71)))) (q4 (q8.run (q16.run (q27.run q71)))) (q9 (q16.run (q27.run q71)))
                                                  (q17 (q27.run q71)) (q28 q71) :); (Transfer.doneBase q27.stage _ (Transfer.finish _ _ q70 q73) :) :); (Transfer.discharge _ _ (HFin q24) _ _ q26 q75 :) :); (Transfer.discharge _ _ (HFin
                                                  (hval i)) _ _ q15 q76 :) :); (Transfer.discharge _ _ (HFin n) _ _ q7 q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q79 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Letter) q81 :)
                                                exact Transfer.doneClose _ _ q83); rename_i qc1 qc0; clear n total_init A hn nh qc1 i qc0 this a b e; intro A n i a b); rfl] at e
  exact e

lemma total_zero (h : R.Rules k) (F : Hy Stack) (hn : G.Mod n) : R.total 0 n hn F = 0 := by
  have := Scale.small_hFin hn
  dsimp only [total]
  rw [show R.entry 0 hn F = fun _ => 0 by funext i; exact score_zero h ..,
    Scale.sum_const,mul_zero]

end Dense.Runner
end OAI.NumberTheory.RankCircuits.HX
