-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Noise
public import OAI.NumberTheory.EllipticRank.Flux.Shade

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

variable {m : Mill z} {X : m.C.Obj}

theorem Bare.charge_hull_le (h : Bare X) (W : m.C.Zone X.wire) :
    charge m (X.hull W) ≤ m.ht W := by
  change m.ht (W ⊓ X.num ⊔ X.den) ≤ _
  apply (m.ht_isWeight.sup_le ..).trans
  rw [h.2,add_zero]
  exact (m.ht_isWeight.inf_le ..).trans_eq (by rw [h.1,add_zero])

theorem travel_hull_le (U : X.Sub) (W : m.C.Zone X.wire) :
    (X.hull W).travel U ≤ W.travel U.zone := by
  have s := Zone.travel_sort W X.num U.zone X.num
  have k := Zone.travel_sort (W ⊓ X.num) X.den U.zone X.den
  rw [inf_eq_left.mpr U.hi,Zone.travel_self,add_zero] at s
  rw [sup_eq_left.mpr U.lo,Zone.travel_self,add_zero] at k
  rw [← HX.Obj.Sub.travel_zone]
  exact ((le_add_of_nonneg_left (Zone.travel_nonneg ..)).trans k).trans
    ((le_add_of_nonneg_right (Zone.travel_nonneg ..)).trans s)

variable [z.G.Small z.Ω]

/-- Cost of a cut against rolling noise. -/
def cost (N : z.Ω → X.Sub) (U : X.Sub) :=
  charge m U + m.lip * z.meanRoll (fun i => U.travel (N i))

theorem legal_cost : Legal (fun X => cost (z := z) (m := m) (X := X)) := by unfold cost; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Scale.legal_add J_2) (Plot.app
                                                                              (Plot.app (legal_charge J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) a_2))
                                                                              (Plot.app (Plot.app (Scale.legal_mul J_2) (legal_auto m.lip J_2)) (Plot.app (Input.legal_meanRoll z J_2) (plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app
  (Plot.app (Obj.Sub.legal_travel J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_2 J_3)
  (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) a_3))))

/-- Quote for cut cost, as in `Stamp.Aware`. -/
structure Approved (N : z.Ω → X.Sub) (v : z.G.R) : Prop where
  upper (U : X.Sub) : v ≤ cost N U + m.δ * charge m U
  lower : ∃ W : X.Sub, cost N W ≤ v

variable {r : Pool z}

/-- Quote via PP recipe. -/
def approval {N : z.Ω → X.Sub} (d : ∀ i, Shade r (N i)) (hd : Legal d) : z.G.R :=
  noise (hd := by exact fun I => plot_fun fun J r_1 x a => plot_val (Plot.app (hd J) a)) m (fun i => (d i).val)

set_option maxRecDepth 100000 in
theorem legal_approval :
    Legal (fun X (N : z.Ω → HX.Obj.Sub X) (d : ∀ i, Shade r (N i)) hd =>
      approval (m := m) d hd) := by unfold approval; (set_option backward.isDefEq.respectTransparency false in
                                                      rename_i qi1
                                                      have q5 := Input.instLightGMarks z
                                                      let q6 := m.C
                                                      let q8 := q6.zoneSpace
                                                      let q13 := internalSpace Dyn
                                                      let q14 := Space.hom q13 q8
                                                      let q19 := Space.prod (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod q13 q13)))
                                                      let q20 := Space.hom q13 q19
                                                      have q63 := fun {q51 : HX.Obj q6} {q52 : Pool z} {q53 : NSA.Obj.El (Input.Ω z) → Obj.Sub q51} (q54 : (i : NSA.Obj.El (Input.Ω z)) → Shade q52 (q53 i)) (q55 : Legal q54) (q56 : Probe) =>
                                                        have q61 := (fun (q57 : Probe) (q58 : NSA.Obj.El (Arr q57.obj q56.obj)) (q59 : NSA.Obj.El q57.obj → NSA.Obj.El (Input.Ω z)) (q60 : Plot q59) => plot_val (Plot.app (q55 q57) q60) :);
                                                        (@plot_fun q56 (fun i => NSA.Obj.El (Input.Ω z)) (fun i x => Pool.Paint q52 q51.wire) q13 q19 (fun i => instLawElInternalSpaceDyn (Input.Ω z)) (fun i x =>
                                                           Pool.Paint.instLawProdInternalSpaceDyn) (fun i i_1 => (q54 i_1).val) q61 :)
                                                      let q66 := Space.hom (trivialSpace Unit) (Space.witness q13)
                                                      let q69 := Space.hom q20 q66
                                                      exact fun (q1 : Probe) => have q71 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj q6) (q7 : Plot q4) => have q68 := (fun (q9 : Probe)
                                                        (q10 : NSA.Obj.El (Arr q9.obj q2.obj)) (q11 : (j : NSA.Obj.El q9.obj) → NSA.Obj.El (Input.Ω z) → Obj.Sub (q4 (ieval q10 j))) (q12 : Plot q11) => have q65 := (fun (q15 : Probe)
                                                        (q16 : NSA.Obj.El (Arr q15.obj q9.obj)) (q17 : (j : NSA.Obj.El q15.obj) → (i : NSA.Obj.El (Input.Ω z)) → Shade r (q11 (ieval q16 j) i)) (q18 : Plot q17) => have q50 := (fun
                                                        (q21 : Probe) (q22 : NSA.Obj.El (Arr q21.obj q15.obj)) (q23 : ∀ (j : NSA.Obj.El q21.obj), Legal (q17 (ieval q22 j))) (q24 : Plot q23) => have q25 := (Plot.app
                                                        (@legal_ieval_const q21.obj q15.obj q22 q21) (plot_id q21) :); have q26 := (Plot.app (@legal_ieval_const q15.obj q9.obj q16 q21) q25 :); have q27 := (Plot.app
                                                        (@legal_ieval_const q9.obj q2.obj q10 q21) q26 :); have q28 := (Plot.app (@Obj.legal_wire z.G (Input.sig z) q6 q21) (Plot.app (Plot.asLegal q7 q21) q27) :); have q36 := (fun
                                                        (q29 : Probe) (q30 : NSA.Obj.El (Arr q29.obj q21.obj)) (q31 : NSA.Obj.El q29.obj → NSA.Obj.El (Input.Ω z)) (q32 : Plot q31) => have q33 := (Plot.app
                                                        (@legal_ieval_const q29.obj q21.obj q30 q29) (plot_id q29) :); have q34 := (Plot.app (@legal_ieval_const q21.obj q15.obj q22 q29) q33 :); have q35 := (Plot.app (Plot.app
                                                        (Plot.asLegal q18 q29) q34) q32 :); (plot_val q35 :) :); have q37 := (@plot_fun q21 (fun i => NSA.Obj.El (Input.Ω z)) (fun i x => Pool.Paint r (q4 (ieval q10 (ieval q16
                                                        (ieval q22 i)))).wire) q13 q19 (fun i => instLawElInternalSpaceDyn (Input.Ω z)) (fun i x => Pool.Paint.instLawProdInternalSpaceDyn) (fun i i_1 => (q17 (ieval q22 i) i_1).val) q36 :);
                                                        have q38 := (Plot.app (Plot.app (@legal_noise _ r qi1 m q21) q28) q37 :); have q48 := (fun (q39 : NSA.Obj.El q21.obj) => fun (q40 : Probe) => have q45 := (fun (q41 : Probe)
                                                        (q42 : NSA.Obj.El (Arr q41.obj q40.obj)) (q43 : NSA.Obj.El q41.obj → NSA.Obj.El (Input.Ω z)) (q44 : Plot q43) => plot_val (Plot.app (q23 q39 q41) q44) :); (@plot_fun q40 (fun i =>
                                                        NSA.Obj.El (Input.Ω z)) (fun i x => Pool.Paint r (q4 (ieval q10 (ieval q16 (ieval q22 q39)))).wire) q13 q19 (fun i => instLawElInternalSpaceDyn (Input.Ω z)) (fun i x =>
                                                        Pool.Paint.instLawProdInternalSpaceDyn) (fun i i_1 => (q17 (ieval q22 q39) i_1).val) q45 :) :); (@Plot.app _ _ _ _ _ _ _ _ q38 q48 (@plot_proof q21 _ q48) :) :); (@plot_fun q15
                                                        (fun i => Legal (q17 i)) (fun i x => Scale.R z.G) (trivialSpace Unit) (Space.witness q13) (fun i => instLawTrivialSpaceUnit (Legal (q17 i))) (fun i x =>
                                                        Scale.instLawRWitnessInternalSpaceDyn z.G) (fun i hd => noise m (fun i_1 => (q17 i i_1).val) (q63 (q17 i) hd)) q50 :) :); (@plot_fun q9 (fun i => (i_1 : NSA.Obj.El
                                                        (Input.Ω z)) → Shade r (q11 i i_1)) (fun i x => Legal x → Scale.R z.G) q20 q66 (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun i d hd => noise m (fun i_1 => (d i_1).val)
                                                        (q63 d hd)) q65 :) :); (@plot_fun q2 (fun i => NSA.Obj.El (Input.Ω z) → Obj.Sub (q4 i)) (fun i x => (d : (i_1 : NSA.Obj.El (Input.Ω z)) → Shade r
                                                        (x i_1)) → Legal d → Scale.R z.G) q14 q69 (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun i N d hd => noise m (fun i_1 => (d i_1).val) (q63 d hd)) q68 :) :);
                                                        (@plot_fun q1 (fun i => HX.Obj q6) (fun i x => (N : NSA.Obj.El (Input.Ω z) → Obj.Sub x) → (d : (i : NSA.Obj.El (Input.Ω z)) → Shade r (N i)) → Legal d → Scale.R z.G)
                                                           (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} q8 q8)) (Space.hom q14 q69) (fun i => Obj.instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom)
                                                           (fun i X N d hd => noise m (fun i => (d i).val) (q63 d hd)) q71 :))

/-- Cut cost quotation in a bare carrier: the zone-level winner
  clamps to a cut without increasing charge or travel to noise. -/
theorem approved {N : z.Ω → X.Sub} (d : ∀ i, Shade r (N i))
    (hx : Bare X) (hN : Legal N) (hd : Legal d) :
    Approved N (approval d hd) := by
  have h := noise_aware (hd := by exact fun I => plot_fun fun J r_1 x a => plot_val (Plot.app (hd J) a)) m (fun i => (d i).val)
  rw [show (fun i => (d i).val.read m) = fun i => (N i).zone from funext fun i => (d i).prop] at h
  obtain ⟨W,hw⟩ := h.lower
  refine ⟨fun U => (h.upper U.zone).trans_eq ?_,X.hull W, le_trans ?_ hw⟩
  · simp only [cost,HX.Obj.Sub.travel_zone, charge]; ring
  · unfold cost
    exact add_le_add (hx.charge_hull_le _) (mul_le_mul_of_nonneg_left
      (meanRoll_mono (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Obj.Sub.legal_travel J) (legal_auto X J)) (legal_auto (Obj.hull X W) J)) (Plot.app (hN J) a))
         (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Zone.legal_travel J) (legal_auto X.wire J)) (legal_auto W J)) (Plot.app (Plot.app (Obj.Sub.legal_zone J) (legal_auto X J)) (Plot.app (hN J) a))) (fun i =>
        travel_hull_le ..)) m.lip_nonneg)
