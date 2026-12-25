-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Merge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

/-- `Reads x n a X` means the list, interpreted on the score range
`a` to `a+n`, passes as `X`. -/
structure Reads (x : ℤˢ → V.Sector) (n a : ℤˢ) (X : O.Flag) : Prop where
  ready : v.Ready n x
  clean : v.clean x
  box : X.ZOn a (a+n)
  cut (i) : v.pass (x i) = X.cut (a+i : ℤˢ)

variable {v} {m n a b : ℤˢ} {X Y : O.Flag}
variable {x y : ℤˢ → V.Sector}

theorem Reads.unique (r : v.Reads x m a X) (s : v.Reads x n a Y) : X = Y :=
  r.box.integral.ext s.box.integral fun t => by
    simpa using (r.cut (t-a)).symm.trans (s.cut (t-a))

namespace Ready

variable (h : v.Ready n x) (cx : v.clean x)
include h cx

theorem pass_steps : Flag.StepCuts (fun i => v.send _ (cx (i-a))) a (a+n) where
  anti _ _ e := v.pass_mono (cx _) (cx _) (h.anti (by linarith))
  full := by rw [send,h.below (by linarith),v.pass_north]
  empty _ e := by rw [send,h.above (by linarith),v.pass_south]

def decode (mn : FitsZ G n) (a : ℤˢ) (ma : G.Mod a) : O.Flag :=
  (h.pass_steps (a := a) cx).flag (by linarith [mn.nn]) ma
    (by push_cast; (set_option backward.isDefEq.respectTransparency false in
                    let q2 : (Hy ℝ) := hintCast a + hintCast n
                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                    let q6 := Tropic.Step.one q5
                    have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                    let q10 := Tropic.Step.two q5
                    have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast n) fun h => hintCast a) }) 3 (hintCast a) 7 rfl rfl
                    have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast n) fun h => hintCast a) }) 2 (hintCast n) 7 rfl rfl
                    have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast n) fun h => hintCast a) }) 1 q2 7 rfl rfl
                    have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q2)
                    have q15 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q14)
                    have q24 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast n) fun h => hintCast a) }) 0 q6 7 rfl rfl
                    have q27 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast n) fun h => hintCast a) }) (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                    have q29 := fun (q1 : ¬Scale.Mod G q2) => have q19 := (fun (q16 : Tropic.Cmp q5 q10 q2 (hintCast a)) => have q17 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ _ _ _ _ q11 q6 _
                      (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) ma (@Tropic.Step.cmp_link q5 q10 q2 _ q16 (@Tropic.Step.cmp_z q5 _ q2 q6 q1)) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 _ _ q11 q16
                      (@Tropic.Step.cmp_z q5 _ q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) _ _ q13 q1 q8 _ q17 (@Tropic.checked q5 _ _ 7 rfl rfl) :);
                      (Tropic.Mag.finish _ _ q18 :) :); have q22 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2 (hintCast n)) => have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q19)
                      (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q9) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q15 _ q20) 0
                      (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :); have q23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :);
                      have q25 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q24 (FitsZ.mod mn) q23 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q26 := (Tropic.Mag.plus _ _ _ _ q25 _ (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 _ _ q12
                      (Classical.byContradiction q22) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q13 q1 q8 _ q26 q27 :); (Tropic.Mag.finish _ _ q28 :)
                    exact Classical.byContradiction q29)) (by have lx : Legal x := h.leg; exact fun I => plot_fun fun J r x_1 a_1 => Plot.app (Plot.app (legal_send v J) (Plot.app (lx J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) a_1) (legal_auto a J))))) (plot_proof fun i => cx (x_1 i - a)))

omit h cx in
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem legal_decode : Legal (@decode G H D κ C κ₂ E V O v) := by unfold decode; (set_option backward.isDefEq.respectTransparency false in
                                                                                           let q6 := internalSpace Dyn
                                                                                           let q11 := Space.hom q6 (Space.prod E.zoneSpace E.zoneSpace)
                                                                                           let q16 := trivialSpace Unit
                                                                                           have q75 := fun {q71 : NSA.Obj.El (fixed ℤ) → Sector V} (q72 : clean v q71) (q73 : NSA.Obj.El (fixed ℤ)) (q74 : NSA.Obj.El (fixed ℤ)) => q72
                                                                                             (q74 - q73)
                                                                                           have q86 := @instIsStrictOrderedRingHy _ _ _ Int.instIsStrictOrderedRing
                                                                                           have q102 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                           let q103 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q102 }
                                                                                           let q104 := Tropic.Step.one q103
                                                                                           have q106 := fun (q101 : Tropic.Good q103 false false q104) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q101)
                                                                                           let q108 := Tropic.Step.two q103
                                                                                           have q161 := @pass_steps G H D κ C κ₂ E V O v
                                                                                           have q172 := fun {q162 : NSA.Obj.El (fixed ℤ)} (q163 : FitsZ G q162) (q164 : NSA.Obj.El (fixed ℤ)) =>
                                                                                             have q166 := ((by norm_num : (q164 + q162 - q164 + (0 - q162) = 0)) :); have q168 := (@Mathlib.Tactic.Linarith.sub_nonpos_of_le _ _ _
                                                                                             (@IsStrictOrderedRing.toIsOrderedRing _ _ _ q86) _ _ (FitsZ.nn q163) :); have q171 := (fun (q165 : q164 + q162 < q164) =>
                                                                                             have q167 := (@Mathlib.Tactic.Linarith.sub_neg_of_lt _ _ _ (@IsStrictOrderedRing.toIsOrderedRing _ _ _ q86) _ _ q165 :);
                                                                                             have q169 := (@Mathlib.Tactic.Linarith.add_lt_of_neg_of_le _ _ _ q86 _ _ _ q167 q168 :); have q170 := (Eq.mp (@congrArg _ Prop _ _ (fun _a =>
                                                                                             _a < 0) q166) q169 :); (Mathlib.Tactic.Linarith.lt_irrefl q170 :) :); (le_of_not_gt q171 :)
                                                                                           have q203 : (∀ {q173 : NSA.Obj.El (fixed ℤ)}, FitsZ G q173 → ∀ (q175 : NSA.Obj.El (fixed ℤ)), Scale.Mod G (hintCast q175) → Scale.Mod G (hintCast
                                                                                             (q175 + q173))) := fun {q173 : NSA.Obj.El (fixed ℤ)} (q174 : FitsZ G q173) (q175 : NSA.Obj.El (fixed ℤ)) (q176 : Scale.Mod G (hintCast q175)) =>
                                                                                             have q177 := (@congrArg _ Prop _ _ (Scale.Mod G) (@hintCast_add ℝ Real.instRing q175 q173) :); let q179 : (Hy ℝ) := hintCast q175 + hintCast q173;
                                                                                             have q181 := (Tropic.spot_intro q103 ({ base := 7, env := Tropic.fork q103 1 (Tropic.fork q103 0 (fun h => q104) fun h => q179) (Tropic.fork q103 2
                                                                                             (fun h => hintCast q173) fun h => hintCast q175) }) 3 (hintCast q175) 7 rfl rfl :); have q182 := (Tropic.spot_intro q103
                                                                                             ({ base := 7, env := Tropic.fork q103 1 (Tropic.fork q103 0 (fun h => q104) fun h => q179) (Tropic.fork q103 2 (fun h => hintCast q173) fun h =>
                                                                                             hintCast q175) }) 2 (hintCast q173) 7 rfl rfl :); have q183 := (Tropic.spot_intro q103
                                                                                             ({ base := 7, env := Tropic.fork q103 1 (Tropic.fork q103 0 (fun h => q104) fun h => q179) (Tropic.fork q103 2 (fun h => hintCast q173) fun h =>
                                                                                             hintCast q175) }) 1 q179 7 rfl rfl :); have q184 := (Tropic.Lin.radd _ _ _ _ q181 _ _ q182 _ _ q183 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q179) :);
                                                                                             have q185 := (Tropic.Lin.ofZero _ _ false q179 _ (Tropic.Lin.rzNeg _ _ _ q184) :); have q197 := (Tropic.spot_intro q103
                                                                                             ({ base := 7, env := Tropic.fork q103 1 (Tropic.fork q103 0 (fun h => q104) fun h => q179) (Tropic.fork q103 2 (fun h => hintCast q173) fun h =>
                                                                                             hintCast q175) }) 0 q104 7 rfl rfl :); have q201 := (fun (q178 : ¬Scale.Mod G q179) => have q189 := (fun (q186 : Tropic.Cmp q103 q108 q179
                                                                                             (hintCast q175)) => have q187 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q103 _ _ _ _ _ q181 q104 _
                                                                                             (@Tropic.spot_intro q103 _ 0 q104 7 rfl rfl) q176 (@Tropic.Step.cmp_link q103 q108 q179 _ q186 (@Tropic.Step.cmp_z q103 _ q179 q104 q178))
                                                                                             (Tropic.Mag.rootMark q103 (Scale.v G))) _ (@Tropic.Mag.weak q103 _ _ q108 q179 _ q183 _ _ q181 q186 (@Tropic.Step.cmp_z q103 _ q179 q104 q178)
                                                                                             (@Tropic.Mag.twoMark q103 _)) :); have q188 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                             (@Tropic.spot_intro q103 _ 0 q104 7 rfl rfl) _ _ q183 q178 q106 _ q187 (@Tropic.checked q103 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q188 :) :);
                                                                                             have q190 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q181 q189 :); have q193 := (Tropic.Step.cmp_z q103 (Scale.v G) q179 q104 q178 :);
                                                                                             have q195 := (fun (q180 : ¬Tropic.Cmp q103 q108 q179 (hintCast q173)) => have q191 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q182 q180 :);
                                                                                             have q192 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) q190 (Tropic.Pack.spot (Nat.pow 7 2)) q191 :);
                                                                                             (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q103 _ 1 q179 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q185 _ q192) 0
                                                                                             (@Tropic.checked q103 _ _ 7 rfl rfl) q193 :) :); have q196 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q195) q193 :);
                                                                                             have q198 := (Tropic.Mag.weak _ _ _ _ _ _ q182 _ _ q197 (FitsZ.mod q174) q196 (Tropic.Mag.rootMark q103 (Scale.v G)) :);
                                                                                             have q199 := (Tropic.Mag.plus _ _ _ _ q198 _ (@Tropic.Mag.weak q103 _ _ q108 q179 _ q183 _ _ q182 (Classical.byContradiction q195) q193
                                                                                             (@Tropic.Mag.twoMark q103 _)) :); have q200 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q103 _ 0 q104 7 rfl rfl) _ _
                                                                                             (@Tropic.spot_intro q103 _ 1 q179 7 rfl rfl) q178 q106 _ q199 (@Tropic.checked q103 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q200 :) :);
                                                                                             (Eq.mpr (id q177) (Classical.byContradiction q201) :)
                                                                                           have q228 := fun {q204 : NSA.Obj.El (fixed ℤ)} {q205 : NSA.Obj.El (fixed ℤ) → Sector V} (q206 : Ready v q204 q205) (q207 : clean v q205)
                                                                                             (q208 : NSA.Obj.El (fixed ℤ)) => fun (q209 : Probe) => have q225 := (fun (q210 : Probe) (q211 : NSA.Obj.El (Arr q210.obj q209.obj))
                                                                                             (q212 : NSA.Obj.El q210.obj → NSA.Obj.El (fixed ℤ)) (q213 : Plot q212) => have q216 := (fun (q214 : NSA.Obj.El q210.obj) =>
                                                                                             @instSubHy._proof_1 ℤ Int.instSub (q212 q214) q208 :); have q217 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                                                             (Option Unit))) Transfer.Prog.empty q210 :); have q218 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℤ)) q208 q210 :);
                                                                                             have q219 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) (Transfer.Prog.plot_push _ (fun ρ => ℤ) q217 q213) q218 :); have q220 := (Plot.app
                                                                                             (leg q206 q210) (@Transfer.Prog.plot_read _ _ _ _ _ _ q216 q219) :); have q221 := (Plot.app (@legal_send G H D κ C κ₂ E V O v q210) q220 :);
                                                                                             have q223 := (fun (q222 : NSA.Obj.El q210.obj) => q207 (q212 q222 - q208) :); (@Plot.app _ _ _ _ _ _ _ _ q221 q223 (@plot_proof q210 _ q223) :) :);
                                                                                             (@plot_fun q209 (fun i => NSA.Obj.El (fixed ℤ)) (fun i x => Obj.Sub O) q6 C.zoneSpace (fun i => instLawElInternalSpaceDyn (fixed ℤ)) (fun i x =>
                                                                                                Sub.instLawZoneSpace) (fun i i_1 => send v (q205 (i_1 - q208)) (q207 (i_1 - q208))) q225 :)
                                                                                           let q233 := Space.hom q6 (Space.hom q16 (Flag.space C))
                                                                                           let q236 := Space.hom q16 q233
                                                                                           let q239 := Space.hom q16 q236
                                                                                           let q242 := Space.hom q16 q239
                                                                                           exact fun (q1 : Probe) => have q244 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (fixed ℤ))
                                                                                             (q5 : Plot q4) => have q241 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El (fixed ℤ) → Sector V)
                                                                                             (q10 : Plot q9) => have q238 := (fun (q12 : Probe) (q13 : NSA.Obj.El (Arr q12.obj q7.obj)) (q14 : ∀ (j : NSA.Obj.El q12.obj), Ready v (q4 (ieval q8
                                                                                             (ieval q13 j))) (q9 (ieval q13 j))) (q15 : Plot q14) => have q235 := (fun (q17 : Probe) (q18 : NSA.Obj.El (Arr q17.obj q12.obj))
                                                                                             (q19 : ∀ (j : NSA.Obj.El q17.obj), clean v (q9 (ieval q13 (ieval q18 j)))) (q20 : Plot q19) => have q232 := (fun (q21 : Probe) (q22 : NSA.Obj.El
                                                                                             (Arr q21.obj q17.obj)) (q23 : ∀ (j : NSA.Obj.El q21.obj), FitsZ G (q4 (ieval q8 (ieval q13 (ieval q18 (ieval q22 j)))))) (q24 : Plot q23) =>
                                                                                             have q230 := (fun (q25 : Probe) (q26 : NSA.Obj.El (Arr q25.obj q21.obj)) (q27 : NSA.Obj.El q25.obj → NSA.Obj.El (fixed ℤ)) (q28 : Plot q27) =>
                                                                                             have q160 := (fun (q29 : Probe) (q30 : NSA.Obj.El (Arr q29.obj q25.obj)) (q31 : ∀ (j : NSA.Obj.El q29.obj), Scale.Mod G (hintCast (q27
                                                                                             (ieval q30 j)))) (q32 : Plot q31) => have q33 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) O q29 :); have q34 := (Plot.app
                                                                                             (@Flag.StepCuts.legal_flag G κ C q29) q33 :); have q35 := (Plot.app (@legal_ieval_const q29.obj q25.obj q30 q29) (plot_id q29) :);
                                                                                             have q36 := (Plot.app q34 (Plot.app (Plot.asLegal q28 q29) q35) :); have q39 := (fun (q37 : NSA.Obj.El q29.obj) =>
                                                                                             @instAddHy._proof_1 ℤ Int.instAdd (q27 (ieval q30 q37)) (q4 (ieval q8 (ieval q13 (ieval q18 (ieval q22 (ieval q26 (ieval q30 q37))))))) :);
                                                                                             have q40 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q29 :); have q41 := (Transfer.Prog.plot_push _
                                                                                             (fun ρ => ℤ) q40 (Plot.app (Plot.asLegal q28 q29) q35) :); have q42 := (Plot.app (@legal_ieval_const q25.obj q21.obj q26 q29) q35 :);
                                                                                             have q43 := (Plot.app (@legal_ieval_const q21.obj q17.obj q22 q29) q42 :); have q44 := (Plot.app
                                                                                             (@legal_ieval_const q17.obj q12.obj q18 q29) q43 :); have q45 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q29) q44 :);
                                                                                             have q46 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q29) q45 :); have q47 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) q41 (Plot.app
                                                                                             (Plot.asLegal q5 q29) q46) :); have q48 := (Plot.app q36 (@Transfer.Prog.plot_read _ _ _ _ _ _ q39 q47) :); have q70 := (fun (q49 : Probe)
                                                                                             (q50 : NSA.Obj.El (Arr q49.obj q29.obj)) (q51 : NSA.Obj.El q49.obj → NSA.Obj.El (fixed ℤ)) (q52 : Plot q51) => have q53 := (Plot.app
                                                                                             (@legal_ieval_const q49.obj q29.obj q50 q49) (plot_id q49) :); have q54 := (Plot.app (@legal_ieval_const q29.obj q25.obj q30 q49) q53 :);
                                                                                             have q55 := (Plot.app (@legal_ieval_const q25.obj q21.obj q26 q49) q54 :); have q56 := (Plot.app
                                                                                             (@legal_ieval_const q21.obj q17.obj q22 q49) q55 :); have q57 := (Plot.app (@legal_ieval_const q17.obj q12.obj q18 q49) q56 :);
                                                                                             have q58 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q49) q57 :); have q61 := (fun (q59 : NSA.Obj.El q49.obj) =>
                                                                                             @instSubHy._proof_1 ℤ Int.instSub (q51 q59) (q27 (ieval q30 (ieval q50 q59))) :); have q62 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                                                             (Option Unit))) Transfer.Prog.empty q49 :); have q63 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) (Transfer.Prog.plot_push _ (fun ρ => ℤ) q62 q52)
                                                                                             (Plot.app (Plot.asLegal q28 q49) q54) :); have q64 := (Plot.app (Plot.app (Plot.asLegal q10 q49) q58)
                                                                                             (@Transfer.Prog.plot_read _ _ _ _ _ _ q61 q63) :); have q65 := (Plot.app (@legal_send G H D κ C κ₂ E V O v q49) q64 :); have q68 := (fun
                                                                                             (q66 : NSA.Obj.El q49.obj) => q19 (ieval q22 (ieval q26 (ieval q30 (ieval q50 q66)))) (q51 q66 - q27 (ieval q30 (ieval q50 q66))) :);
                                                                                             (@Plot.app _ _ _ _ _ _ _ _ q65 q68 (@plot_proof q49 _ q68) :) :); have q76 := (@plot_fun q29 (fun i => NSA.Obj.El (fixed ℤ)) (fun i x =>
                                                                                             Obj.Sub O) q6 C.zoneSpace (fun i => instLawElInternalSpaceDyn (fixed ℤ)) (fun i x => Sub.instLawZoneSpace) (fun i i_1 => send v (q9 (ieval q13
                                                                                             (ieval q18 (ieval q22 (ieval q26 (ieval q30 i))))) (i_1 - q27 (ieval q30 i))) (q75 (q19 (ieval q22 (ieval q26 (ieval q30 i)))) (q27
                                                                                             (ieval q30 i)) i_1)) q70 :); have q80 := (fun (q77 : NSA.Obj.El q29.obj) => have q78 := (q14 (ieval q18 (ieval q22 (ieval q26
                                                                                             (ieval q30 q77)))) :); (@pass_steps _ _ _ _ _ _ _ _ _ _ _ (q27 (ieval q30 q77)) _ q78 (q19 (ieval q22 (ieval q26 (ieval q30 q77)))) :) :);
                                                                                             have q81 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q48 q76) q80 (@plot_proof q29 _ q80) :);
                                                                                             have q91 : (∀ (q82 : NSA.Obj.El q29.obj), q27 (ieval q30 q82) ≤ q27 (ieval q30 q82) + q4 (ieval q8 (ieval q13 (ieval q18 (ieval q22 (ieval q26
                                                                                               (ieval q30 q82))))))) := (fun (q82 : NSA.Obj.El q29.obj) => let q84 := (ieval q30 q82 :); have q85 := ((by norm_num : (q27 q84 + q4 (ieval q8
                                                                                             (ieval q13 (ieval q18 (ieval q22 (ieval q26 q84))))) - q27 q84 + (0 - q4 (ieval q8 (ieval q13 (ieval q18 (ieval q22 (ieval q26 q84)))))) = 0)) :);
                                                                                             have q87 := (@Mathlib.Tactic.Linarith.sub_nonpos_of_le _ _ _ (@IsStrictOrderedRing.toIsOrderedRing _ _ _ q86) _ _ (FitsZ.nn (q23
                                                                                             (ieval q26 q84))) :); have q90 := (fun (q83 : q27 q84 + q4 (ieval q8 (ieval q13 (ieval q18 (ieval q22 (ieval q26 q84))))) < q27 q84) =>
                                                                                             have q88 := (@Mathlib.Tactic.Linarith.add_lt_of_neg_of_le _ _ _ q86 _ _ _ (@Mathlib.Tactic.Linarith.sub_neg_of_lt _ _ _
                                                                                             (@IsStrictOrderedRing.toIsOrderedRing _ _ _ q86) _ _ q83) q87 :); have q89 := (Eq.mp (@congrArg _ Prop _ _ (fun _a => _a < 0) q85) q88 :);
                                                                                             (Mathlib.Tactic.Linarith.lt_irrefl q89 :) :); (le_of_not_gt q90 :) :); have q92 := (@Plot.app _ _ _ _ _ _ _ _ q81 q91 (@plot_proof q29 _ q91) :);
                                                                                             have q94 := (plot_proof (fun (q93 : NSA.Obj.El q29.obj) => q31 q93) :); have q95 := (@Plot.app _ _ _ _ _ _ _ _ q92 (fun
                                                                                             (q93 : NSA.Obj.El q29.obj) => q31 q93) q94 :); have q133 : (∀ (q96 : NSA.Obj.El q29.obj), Scale.Mod G (hintCast (q27 (ieval q30 q96) + q4 (ieval q8
                                                                                                                                              (ieval q13 (ieval q18 (ieval q22 (ieval q26 (ieval q30 q96))))))))) := (fun
                                                                                             (q96 : NSA.Obj.El q29.obj) => have q97 := (@hintCast_add ℝ Real.instRing (q27 (ieval q30 q96)) (q4 (ieval q8 (ieval q13 (ieval q18 (ieval q22
                                                                                             (ieval q26 (ieval q30 q96))))))) :); let q99 : (Hy ℝ) := hintCast (q4 (ieval q8 (ieval q13 (ieval q18 (ieval q22 (ieval q26 (ieval q30 q96)))))));
                                                                                             let q100 := (hintCast (q27 (ieval q30 q96)) + q99 :); have q109 := (Tropic.spot_intro q103
                                                                                             ({ base := 7, env := Tropic.fork q103 1 (Tropic.fork q103 0 (fun h => q104) fun h => q100) (Tropic.fork q103 2 (fun h => q99) fun h => hintCast
                                                                                             (q27 (ieval q30 q96))) }) 3 (hintCast (q27 (ieval q30 q96))) 7 rfl rfl :); have q110 := (Tropic.spot_intro q103
                                                                                             ({ base := 7, env := Tropic.fork q103 1 (Tropic.fork q103 0 (fun h => q104) fun h => q100) (Tropic.fork q103 2 (fun h => q99) fun h => hintCast
                                                                                             (q27 (ieval q30 q96))) }) 2 q99 7 rfl rfl :); have q111 := (Tropic.spot_intro q103
                                                                                             ({ base := 7, env := Tropic.fork q103 1 (Tropic.fork q103 0 (fun h => q104) fun h => q100) (Tropic.fork q103 2 (fun h => q99) fun h => hintCast
                                                                                             (q27 (ieval q30 q96))) }) 1 q100 7 rfl rfl :); have q112 := (Tropic.Lin.radd _ _ _ _ q109 _ _ q110 _ _ q111 (@Eq.refl (NSA.Obj.El
                                                                                             (fixed ℝ)) q100) :); have q113 := (Tropic.Lin.ofZero _ _ false q100 _ (Tropic.Lin.rzNeg _ _ _ q112) :); have q126 := (Tropic.spot_intro q103
                                                                                             ({ base := 7, env := Tropic.fork q103 1 (Tropic.fork q103 0 (fun h => q104) fun h => q100) (Tropic.fork q103 2 (fun h => q99) fun h => hintCast
                                                                                             (q27 (ieval q30 q96))) }) 0 q104 7 rfl rfl :); have q129 := (Tropic.checked q103
                                                                                             ({ base := 7, env := Tropic.fork q103 1 (Tropic.fork q103 0 (fun h => q104) fun h => q100) (Tropic.fork q103 2 (fun h => q99) fun h => hintCast
                                                                                             (q27 (ieval q30 q96))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl :); have q131 := (fun
                                                                                             (q98 : ¬Scale.Mod G q100) => have q119 := (fun (q114 : Tropic.Cmp q103 q108 q100 (hintCast (q27 (ieval q30 q96)))) =>
                                                                                             have q115 := (Tropic.Step.cmp_link _ _ _ _ q114 (Tropic.Step.cmp_z q103 (Scale.v G) q100 q104 q98) :);
                                                                                             have q116 := (Tropic.Mag.weak _ _ _ _ _ _ q109 _ _ (@Tropic.spot_intro q103 _ 0 q104 7 rfl rfl) (q31 q96) q115 (Tropic.Mag.rootMark q103
                                                                                             (Scale.v G)) :); have q117 := (Tropic.Mag.plus _ _ _ _ q116 _ (@Tropic.Mag.weak q103 _ _ q108 q100 _ q111 _ _ q109 q114 (Tropic.Step.cmp_z q103
                                                                                             (Scale.v G) q100 q104 q98) (@Tropic.Mag.twoMark q103 _)) :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                             (@Tropic.spot_intro q103 _ 0 q104 7 rfl rfl) _ _ q111 q98 q106 _ q117 (@Tropic.checked q103 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q118 :) :);
                                                                                             have q120 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q109 q119 :); have q124 := (fun (q107 : ¬Tropic.Cmp q103 q108 q100 q99) =>
                                                                                             have q121 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q110 q107 :); have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) q120
                                                                                             (Tropic.Pack.spot (Nat.pow 7 2)) q121 :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q103 _ 1 q100 7 rfl rfl) _
                                                                                             (Tropic.Lin.plus _ _ _ _ _ q113 _ q122) 0 (@Tropic.checked q103 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q103 (Scale.v G) q100 q104 q98) :) :);
                                                                                             have q125 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q124) (Tropic.Step.cmp_z q103 (Scale.v G) q100 q104 q98) :);
                                                                                             have q127 := (Tropic.Mag.weak _ _ _ _ _ _ q110 _ _ q126 (FitsZ.mod (q23 (ieval q26 (ieval q30 q96)))) q125 (Tropic.Mag.rootMark q103
                                                                                             (Scale.v G)) :); have q128 := (Tropic.Mag.plus _ _ _ _ q127 _ (@Tropic.Mag.weak q103 _ _ q108 q100 _ q111 q99 _ q110
                                                                                             (Classical.byContradiction q124) (Tropic.Step.cmp_z q103 (Scale.v G) q100 q104 q98) (@Tropic.Mag.twoMark q103 _)) :);
                                                                                             have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ q126 _ _ q111 q98 q106 _ q128 q129 :); (Tropic.Mag.finish _ _ q130 :) :); (Eq.mpr (id
                                                                                             (@congrArg _ Prop _ _ (Scale.Mod G) q97)) (Classical.byContradiction q131) :) :); have q134 := (@Plot.app _ _ _ _ _ _ _ _ q95 q133
                                                                                             (@plot_proof q29 _ q133) :); have q158 : (∀ (q135 : NSA.Obj.El q29.obj) (q136 : Probe), Plot fun (i : NSA.Obj.El q136.obj) (i_1 : NSA.Obj.El
                                                                                                                            (fixed ℤ)) => send v (q9 (ieval q13 (ieval q18 (ieval q22 (ieval q26 (ieval q30 q135))))) (i_1 - q27
                                                                                                                            (ieval q30 q135))) (q19 (ieval q22 (ieval q26 (ieval q30 q135))) (i_1 - q27 (ieval q30 q135)))) := (fun
                                                                                             (q135 : NSA.Obj.El q29.obj) => let q141 := (ieval q22 (ieval q26 (ieval q30 q135)) :); let q143 := (q27 (ieval q30 q135) :);
                                                                                             have q155 := (q19 q141 :); (fun (q136 : Probe) => have q154 := (fun (q137 : Probe) (q138 : NSA.Obj.El (Arr q137.obj q136.obj))
                                                                                             (q139 : NSA.Obj.El q137.obj → NSA.Obj.El (fixed ℤ)) (q140 : Plot q139) => have q145 := (fun (q142 : NSA.Obj.El q137.obj) =>
                                                                                             @instSubHy._proof_1 ℤ Int.instSub (q139 q142) q143 :); have q146 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                                                             (Option Unit))) Transfer.Prog.empty q137 :); have q147 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℤ)) q143 q137 :);
                                                                                             have q148 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) (Transfer.Prog.plot_push _ (fun ρ => ℤ) q146 q140) q147 :); have q149 := (Plot.app (leg (q14
                                                                                             (ieval q18 q141)) q137) (@Transfer.Prog.plot_read _ _ _ _ _ _ q145 q148) :); have q150 := (Plot.app
                                                                                             (@legal_send G H D κ C κ₂ E V O v q137) q149 :); have q152 := (fun (q151 : NSA.Obj.El q137.obj) => q19 q141 (q139 q151 - q143) :);
                                                                                             (@Plot.app _ _ _ _ _ _ _ _ q150 q152 (@plot_proof q137 _ q152) :) :); (@plot_fun q136 (fun i => NSA.Obj.El (fixed ℤ)) (fun i x =>
                                                                                             Obj.Sub O) q6 C.zoneSpace (fun i => instLawElInternalSpaceDyn (fixed ℤ)) (fun i x => Sub.instLawZoneSpace) (fun i i_1 => send v (q9 (ieval q13
                                                                                             (ieval q18 q141)) (i_1 - q143)) (q155 (i_1 - q143))) q154 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ q134 q158 (@plot_proof q29 _ q158) :) :);
                                                                                             (@plot_fun q25 (fun i => Scale.Mod G (hintCast (q27 i))) (fun i x => Obj.Flag O) q16 (Flag.space C) (fun i => instLawTrivialSpaceUnit (Scale.Mod G
                                                                                             (hintCast (q27 i)))) (fun i x => Flag.instLawSpace) (fun i ma => Flag.StepCuts.flag (q161 (q14 (ieval q18 (ieval q22 (ieval q26 i)))) (q19
                                                                                             (ieval q22 (ieval q26 i)))) (q172 (q23 (ieval q26 i)) (q27 i)) ma (q203 (q23 (ieval q26 i)) (q27 i) ma) (q228 (q14 (ieval q18 (ieval q22
                                                                                             (ieval q26 i)))) (q19 (ieval q22 (ieval q26 i))) (q27 i))) q160 :) :); (@plot_fun q21 (fun i => NSA.Obj.El (fixed ℤ)) (fun i x => Scale.Mod G
                                                                                             (hintCast x) → Obj.Flag O) q6 (Space.hom q16 (Flag.space C)) (fun i => instLawElInternalSpaceDyn (fixed ℤ)) (fun i x => instLawForallHom)
                                                                                             (fun i a ma => Flag.StepCuts.flag (q161 (q14 (ieval q18 (ieval q22 i))) (q19 (ieval q22 i))) (q172 (q23 i) a) ma (q203 (q23 i) a ma) (q228 (q14
                                                                                             (ieval q18 (ieval q22 i))) (q19 (ieval q22 i)) a)) q230 :) :); (@plot_fun q17 (fun i => FitsZ G (q4 (ieval q8 (ieval q13 (ieval q18 i)))))
                                                                                             (fun i x => (a : NSA.Obj.El (fixed ℤ)) → Scale.Mod G (hintCast a) → Obj.Flag O) q16 q233 (fun i => instLawTrivialSpaceUnit (FitsZ G (q4 (ieval q8
                                                                                             (ieval q13 (ieval q18 i)))))) (fun i x => instLawForallHom) (fun i mn a ma => Flag.StepCuts.flag (q161 (q14 (ieval q18 i)) (q19 i)) (q172 mn a) ma
                                                                                             (q203 mn a ma) (q228 (q14 (ieval q18 i)) (q19 i) a)) q232 :) :); (@plot_fun q12 (fun i => clean v (q9 (ieval q13 i))) (fun i x => FitsZ G (q4
                                                                                             (ieval q8 (ieval q13 i))) → (a : NSA.Obj.El (fixed ℤ)) → Scale.Mod G (hintCast a) → Obj.Flag O) q16 q236 (fun i => instLawTrivialSpaceUnit (clean v
                                                                                             (q9 (ieval q13 i)))) (fun i x => instLawForallHom) (fun i cx mn a ma => Flag.StepCuts.flag (q161 (q14 i) cx) (q172 mn a) ma (q203 mn a ma) (q228
                                                                                             (q14 i) cx a)) q235 :) :); (@plot_fun q7 (fun i => Ready v (q4 (ieval q8 i)) (q9 i)) (fun i x => clean v (q9 i) → FitsZ G (q4
                                                                                             (ieval q8 i)) → (a : NSA.Obj.El (fixed ℤ)) → Scale.Mod G (hintCast a) → Obj.Flag O) q16 q239 (fun i => instLawTrivialSpaceUnit (Ready v (q4
                                                                                             (ieval q8 i)) (q9 i))) (fun i x => instLawForallHom) (fun i h cx mn a ma => Flag.StepCuts.flag (q161 h cx) (q172 mn a) ma (q203 mn a ma)
                                                                                             (q228 h cx a)) q238 :) :); (@plot_fun q2 (fun i => NSA.Obj.El (fixed ℤ) → Sector V) (fun i x => Ready v (q4 i) x → clean v x → FitsZ G
                                                                                             (q4 i) → (a : NSA.Obj.El (fixed ℤ)) → Scale.Mod G (hintCast a) → Obj.Flag O) q11 q242 (fun i => instLawForallHom) (fun i x => instLawForallHom)
                                                                                             (fun i {x} h cx mn a ma => Flag.StepCuts.flag (q161 h cx) (q172 mn a) ma (q203 mn a ma) (q228 h cx a)) q241 :) :);
                                                                                             (@plot_fun q1 (fun i => NSA.Obj.El (fixed ℤ)) (fun i x =>
                                                                                                {x_1 : NSA.Obj.El (fixed ℤ) → Sector V} → Ready v x x_1 → clean v x_1 → FitsZ G x → (a : NSA.Obj.El (fixed ℤ)) → Scale.Mod G
                                                                                                (hintCast a) → Obj.Flag O) q6 (Space.hom q11 q242) (fun i => instLawElInternalSpaceDyn (fixed ℤ)) (fun i x => instLawForallHom)
                                                                                                (fun i {n} {x} h cx mn a ma => Flag.StepCuts.flag (q161 h cx) (q172 mn a) ma (q203 mn a ma) (q228 h cx a)) q244 :))

theorem reads (mn : FitsZ G n) (a : ℤˢ) (ma : G.Mod a) :
    v.Reads x n a (h.decode cx mn a ma) where
  ready := h
  clean := cx
  box := Flag.StepCuts.zOn _
  cut i := by rw [decode,Flag.StepCuts.cut_int,send,add_sub_cancel_left]

end Ready

theorem reads_nil (v : Vertical D V O) : v.Reads v.nil 0 0 0 where
  ready := v.ready_nil
  clean := v.clean_nil
  box := by rw [add_zero]; exact Flag.zOn_zero
  cut i := by
    simp [nil,Flag.cut_zero, show (i:ℝˢ) ≤ 0 ↔ i ≤ 0 by norm_cast]
    split <;> simp_all

theorem Reads.merge (r : v.Reads x m a X) (s : v.Reads y n b Y) (mx : FitsZ G m) :
    v.Reads (v.merge mx x y) (m+n) (a+b) (X+Y) := by
  have lx : Legal x := r.ready.leg; have ly : Legal y := s.ready.leg
  have := mx.seg
  have := (mx.mono v.fine).seg
  have := mx.ne
  have c : v.clean (v.merge mx x y) := fun k =>
    v.tight_join (by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Sector.legal_inf J) (legal_auto V J)) (Plot.app (lx J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ =>
                       min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read
                       ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto (Transfer.Prog.push
                       ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) m) J) a))) (legal_auto m J))))) (Plot.app (ly J) (Transfer.Prog.plot_read
      ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty k) J)
      (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ)
      (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ =>
      ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) m) J) a))) (legal_auto m J))))))) (fun _ => v.tight_inf
      (r.clean _) (s.clean _))
  refine ⟨ready_merge mx r.ready s.ready,c,?_,fun k => le_antisymm ?_ ?_⟩
  · rw [show a+b+(m+n) = (a+m)+(b+n) by ring]
    exact r.box.add s.box
  · refine v.pass_join_le (by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Sector.legal_inf J) (legal_auto V J)) (Plot.app (lx J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ =>
                                min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read
                                ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto
                                (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) m) J) a))) (legal_auto m J))))) (Plot.app (ly J)
      (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ)
      (fixed ℤ) Transfer.Prog.empty k) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ)
      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
      ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) m) J) a)))
      (legal_auto m J))))))) (fun i => v.tight_inf (r.clean _) (s.clean _)) ?_
    intro i
    rw [v.pass_inf (r.clean _) (s.clean _),r.cut,s.cut]
    exact Flag.le_cut_add (by push_cast; apply le_of_eq; ring)
  · have seg : G.Small (ZSeg a (a+m)) := by
      refine ⟨inferInstance,?_⟩
      rw [ZSeg.card,hintCast_add,show (a:ℝˢ)+m+1-a = (m:ℝˢ)+1 by ring]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 : (Hy ℝ) := hintCast m + 1
       let q3 := max q2 0
       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
       let q6 := Tropic.Step.one q5
       have q7 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 (Tropic.Step.zero q5)) (Tropic.fork q5 1 (fun h => Tropic.Step.zero q5) fun h => q3)) (Tropic.fork q5 4
         (Tropic.fork q5 3 (fun h => hintCast m) fun h => q6) (Tropic.fork q5 5 (fun h => q2) fun h => Tropic.Op.sub q5 q3 q2)) }) 0 (Tropic.Op.sub q5 q3 (Tropic.Step.zero q5)) 11 rfl rfl
       have q8 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 (Tropic.Step.zero q5)) (Tropic.fork q5 1 (fun h => Tropic.Step.zero q5) fun h => q3)) (Tropic.fork q5 4
         (Tropic.fork q5 3 (fun h => hintCast m) fun h => q6) (Tropic.fork q5 5 (fun h => q2) fun h => Tropic.Op.sub q5 q3 q2)) }) 1 (Tropic.Step.zero q5) 11 rfl rfl
       have q9 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 (Tropic.Step.zero q5)) (Tropic.fork q5 1 (fun h => Tropic.Step.zero q5) fun h => q3)) (Tropic.fork q5 4
         (Tropic.fork q5 3 (fun h => hintCast m) fun h => q6) (Tropic.fork q5 5 (fun h => q2) fun h => Tropic.Op.sub q5 q3 q2)) }) 2 q3 11 rfl rfl
       have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (Tropic.Op.subRow q5 q3 (Tropic.Step.zero q5))
       have q11 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzNeg _ _ _ q10)
       let q13 := Tropic.Step.two q5
       have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 4 q6 11 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 5 q2 11 rfl rfl) rfl)) _
         (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 6 _ 11 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 5 q2 11 rfl rfl) q3 _ q9 (@Tropic.Op.subRow q5 q3 q2)))
       have q18 := fun (q16 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q16)
       have q19 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 (Tropic.Step.zero q5)) (Tropic.fork q5 1 (fun h => Tropic.Step.zero q5) fun h => q3)) (Tropic.fork q5 4
         (Tropic.fork q5 3 (fun h => hintCast m) fun h => q6) (Tropic.fork q5 5 (fun h => q2) fun h => Tropic.Op.sub q5 q3 q2)) }) 4 q6 11 rfl rfl
       have q21 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 (Tropic.Step.zero q5)) (Tropic.fork q5 1 (fun h => Tropic.Step.zero q5) fun h => q3)) (Tropic.fork q5 4
         (Tropic.fork q5 3 (fun h => hintCast m) fun h => q6) (Tropic.fork q5 5 (fun h => q2) fun h => Tropic.Op.sub q5 q3 q2)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) 11 rfl rfl
       have q28 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 (Tropic.Step.zero q5)) (Tropic.fork q5 1 (fun h => Tropic.Step.zero q5) fun h => q3)) (Tropic.fork q5 4
         (Tropic.fork q5 3 (fun h => hintCast m) fun h => q6) (Tropic.fork q5 5 (fun h => q2) fun h => Tropic.Op.sub q5 q3 q2)) }) 3 (hintCast m) 11 rfl rfl
       have q29 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 (Tropic.Step.zero q5)) (Tropic.fork q5 1 (fun h => Tropic.Step.zero q5) fun h => q3)) (Tropic.fork q5 4
         (Tropic.fork q5 3 (fun h => hintCast m) fun h => q6) (Tropic.fork q5 5 (fun h => q2) fun h => Tropic.Op.sub q5 q3 q2)) }) 6 (Tropic.Op.sub q5 q3 q2) 11 rfl rfl
       have q36 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 (Tropic.Step.zero q5)) (Tropic.fork q5 1 (fun h => Tropic.Step.zero q5) fun h => q3)) (Tropic.fork q5 4
         (Tropic.fork q5 3 (fun h => hintCast m) fun h => q6) (Tropic.fork q5 5 (fun h => q2) fun h => Tropic.Op.sub q5 q3 q2)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.swap (Tropic.Pack.times
         (Tropic.Pack.spot (Nat.pow 11 2)) 1))) 11 rfl rfl
       have q38 := fun (q1 : ¬Scale.Mod G q3) => have q23 := (fun (q15 : Tropic.Cmp q5 q13 q3 q6) => have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q9 _ _ q19 q15 (Tropic.Step.cmp_z q5 (Scale.v G) q3 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :);
         have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q9 q1 q18 _ q20 q21 :); (Tropic.Mag.finish _ _ q22 :) :); have q24 := (Tropic.Lin.plus q5
         ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 (Tropic.Step.zero q5)) (Tropic.fork q5 1 (fun h => Tropic.Step.zero q5) fun h => q3)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => hintCast m)
         fun h => q6) (Tropic.fork q5 5 (fun h => q2) fun h => Tropic.Op.sub q5 q3 q2)) }) false q3 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 11 2)))))) (Tropic.Lin.ofZero _ _ false q3 _ q14) (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q19 q23) :); have q27 := (fun (q25 : Tropic.Cmp q5 q13 q3 (hintCast m)) =>
         have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q9 q1 q18 _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.weak q5 _ _ _ _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) q6 _ q19 (@FitsZ.mod G m mx) (@Tropic.Step.cmp_link q5 q13 q3 _ q25
         (Tropic.Step.cmp_z q5 (Scale.v G) q3 q6 q1)) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 _ _ q13 q3 _ q9 _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) q25 (Tropic.Step.cmp_z q5 (Scale.v G) q3 q6 q1) (Tropic.Mag.twoMark q5
         (Scale.v G)))) (@Tropic.checked q5 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q26 :) :); have q32 := (fun (q12 : ¬Tropic.Cmp q5 q13 q3 (Tropic.Op.sub q5 q3 q2)) => have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
         (Nat.pow 11 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q28 q27) (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q29 q12) :); (Tropic.Lin.finish q5
         ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 (Tropic.Step.zero q5)) (Tropic.fork q5 1 (fun h => Tropic.Step.zero q5) fun h => q3)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => hintCast m)
         fun h => q6) (Tropic.fork q5 5 (fun h => q2) fun h => Tropic.Op.sub q5 q3 q2)) }) false q3 false (Tropic.Pack.spot (Nat.pow 11 2)) q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6))
         (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 6))))
         (Tropic.Lin.plus _ _ _ _ _ q24 _ q30) 0 (@Tropic.checked q5 _ _ 11 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q3 q6 q1) :) :); have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) (Tropic.Step.cmp_z q5
         (Scale.v G) q3 q6 q1) :); have q34 := (Tropic.Op.maxComp q5 q2 (Tropic.Step.zero q5) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Lin.ofGood _ _ false q3 false _ _ q8 rfl) (Tropic.Pack.spot
         (Nat.pow 11 0)) (Tropic.Lin.ofGood _ _ false q3 false _ _ q7 q34) :); (Tropic.Lin.finish _ _ _ _ false _ q9 _ (Tropic.Lin.plus _ _ _ _ _ q11 _ q35) 0 q36 (Tropic.Step.cmp_z q5 (Scale.v G) q3 q6 q1) :)
       exact Classical.byContradiction q38)
    rw [r.box.add_cut (by linarith [mx.nn])]
    refine Sub.join_le (hU := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (legal_auto O J)) (Plot.app (Plot.app (Plot.app (Flag.legal_cut J) (legal_auto O J)) (legal_auto X J))
                                   (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read
                                   ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto
                                   (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty a) (a + m)) J) a_1)))))) (Plot.app (Plot.app (Plot.app
      (Flag.legal_cut J) (legal_auto O J)) (legal_auto Y J)) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J)
      (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ)
      (fixed ℤ) Transfer.Prog.empty (a + b + k)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ =>
      ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty a) (a + m)) J) a_1)))))))) ?_
    intro i
    let j := ZSeg.val i - a
    rw [show ZSeg.val i = a+j by unfold j; ring,
        show a+b+k-(a+j) = b+(k-j) by ring, ←r.cut,←s.cut,
        ← v.pass_inf (r.clean _) (s.clean _)]
    apply v.pass_mono (v.tight_inf (r.clean _) (s.clean _)) (c k)
    exact le_weave mx r.ready s.ready mx.nn le_rfl k j
      (sub_nonneg.mpr (ZSeg.lo i)) (by unfold j; linarith [ZSeg.hi i])

end OAI.NumberTheory.RankCircuits.XTR.Vertical
