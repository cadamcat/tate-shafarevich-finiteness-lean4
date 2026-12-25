-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Bow
public import OAI.NumberTheory.RankCircuits.Lens.Radial

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096
section
open HX
variable {G : Scale} {σ : Sig G} {C : HX G σ} {X : C.Obj}

lemma RadialView.On.dim_slice {P : RadialView X} {a b l r} (p : P.On a b) (e : l ≤ r) :
    (P.slice l r).range.dim = (P r).range.dim - (P l).range.dim := by
  rw [p.range_slice e, inf_comm,eq_sub_iff_add_eq]
  have im : (P l).image (P r).range = (P l).range := by
    rw [Hom.range,← Hom.image_comp,p.comp,min_eq_left e]
    rfl
  simpa only [im] using (P l).dim_inf_ker_add_image (P r).range

lemma carve {p q : X ⟶ₕ X} (h : q.Projector)
    (l : p.comp q = q) (r : q.comp p = q) (d : p.range.dim = q.range.dim) : p = q := by
  have i : q.range = p.range :=
    Obj.Sub.eq_of_le_of_dim_ge (by nth_rw 1 [← l]; rw [Hom.range,Hom.image_comp]; exact p.image_le_range _)
      d.le
  ext u
  calc
    _ = q (p u) := (h.mem_range.mp (i.symm ▸ p.apply_mem_range u)).symm
    _ = q u := by simpa using Hom.congr r u

lemma carve_id {q : X ⟶ₕ X} (h : q.Projector) (d : q.range.dim = X.dim) :
    q = Hom.id X :=
  (carve h (p := Hom.id X) (by ext; simp) (by ext; simp) (by
    have i : (Hom.id X).range = ⊤ := by ext; simp [Hom.mem_range]
    rw [d,i,Obj.Sub.dim_top])).symm

end

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}

/-- Criterion for regular radial splitting:
modeled interval; arc projection semantics;
uniform density on band; matching total dimension. -/
structure Rainbow (X : z.Stage) (K L : z.soil p) (P : ℝˢ → RadialView X.obj)
    (d a b : ℝˢ) : Prop where
  model : Model X K L
  legal : Legal (P a)
  sign (l r) : Paints X X (P l r) K (z.bow l r)
  pos : 0 < a
  le : a ≤ b
  cap : b ≤ a*p.num
  md : z.G.Mod d
  density : ∀ c ∈ z.fog a b, z.density K L c =ₐ[z.G.v] d
  total : (X.obj.dim / z.unit).val =ₐ[z.G.v] d * hlog (b/a)

namespace Rainbow
variable {z} {X : z.Stage} {K L : z.soil p} {P : ℝˢ → RadialView X.obj}
  {a b d l r : ℝˢ} (h : z.Rainbow X K L P d a b)
include h

lemma dim (x : a ≤ l) (y : l ≤ r) (w : r ≤ b) :
    ((P l r).range.dim / z.unit).val =ₐ[z.G.v] d * hlog (r/l) :=
  (h.sign ..).bow_dim h.model (h.pos.trans_le x) y
    ((w.trans h.cap).trans (mul_le_mul_of_nonneg_right x (by (set_option backward.isDefEq.respectTransparency false in
                                                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                              let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                              let q4 := Tropic.Step.one q3
                                                              have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                              have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (HPrime.num p))
                                                                fun h => HPrime.num p) }) 0 2 11 rfl rfl
                                                              have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (HPrime.num p))
                                                                fun h => HPrime.num p) }) 1 q4 11 rfl rfl
                                                              have q8 := Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ (Tropic.Op.castRow q3 2)
                                                              have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q6 (Tropic.Op.subRow q3 2 (HPrime.num p))
                                                              have q10 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                                                              have q11 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (HPrime.num p))
                                                                fun h => HPrime.num p) }) 3 (HPrime.num p) 11 rfl rfl
                                                              have q13 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (HPrime.num p))
                                                                fun h => HPrime.num p) }) 2 (Tropic.Op.sub q3 2 (HPrime.num p)) 11 rfl rfl
                                                              have q14 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (HPrime.num p))) (Tropic.Op.leSub q3 2 (HPrime.num p)) (HPrime.num_two_le p)
                                                              have q17 := fun (q1 : ¬0 ≤ HPrime.num p) => have q12 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q11 (Tropic.Step.sign_cover q3 (HPrime.num p) q1) :);
                                                                have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13 q14) :); (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2
                                                                                                                  (fun h => Tropic.Op.sub q3 2 (HPrime.num p)) fun h => HPrime.num p) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 1))
                                                                                                                  (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                                  (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))
                                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap
                                                                                                                  (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap
                                                                                                                  (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Lin.plus _ _ _ _ _ q10 _ q15) 1 (@Tropic.checked q3 _ _ 11 rfl rfl)
                                                                                                                  (Tropic.Step.pos_one q3) :)
                                                              exact Classical.byContradiction q17)))) h.md
    (fun c hc => h.density c (z.fog_mono x w hc))

lemma on : (P a).On a b where
  legal := h.legal
  comp _ _ := ((h.sign ..).bow_comp (h.sign ..)).eq_same (h.sign ..) h.model.fits (z.bow_min ..)
  left := (h.sign ..).bow_zero h.model.fits
  right := carve_id ((h.sign ..).bow_proj h.model.fits)
    ((div_left_inj' z.unit_pos.ne').mp (Scale.R.eq_iff.mpr ((h.dim le_rfl h.le le_rfl).trans h.total.symm)))

lemma slice (x : a ≤ l) (y : l ≤ r) (w : r ≤ b) :
    (P a).slice l r = P l r := by
  have plus := z.bow_mono (p := p) x (show r ≤ r from le_rfl)
  have neg := z.bow_sep h.pos x (w.trans h.cap)
  have s := (h.sign a r).sub (h.sign a l) h.model.fits
  apply carve ((h.sign ..).bow_proj h.model.fits)
  · refine (s.comp (h.sign ..) ((z.bow_sends ..).sub (z.bow_sends ..))).eq_same
      (h.sign ..) h.model.fits ?_
    refine Rod.ext (fun c u => ?_)
    simp only [Rod.mul_hit,Rod.sub_hit]
    rw [←Rod.mul_hit,←Rod.mul_hit,plus,neg,Rod.zero_hit,sub_zero]
  · refine ((h.sign ..).bow_comp s).eq_same (h.sign ..) h.model.fits ?_
    rw [z.bow_comm]
    refine Rod.ext (fun c u => ?_)
    simp only [Rod.mul_hit,Rod.sub_hit]
    rw [←Rod.mul_hit,←Rod.mul_hit,plus,neg,Rod.zero_hit,sub_zero]

  · rw [h.on.dim_slice y,← div_left_inj' z.unit_pos.ne',sub_div,Scale.R.eq_iff,Scale.R.val_sub]
    have g : hlog (r/a) - hlog (l/a) = hlog (r/l) := by
      have := h.pos
      (suffices q0 : ∀ {a : ℝ}, 0 < a → ∀ {l : ℝ}, a ≤ l → ∀ {r : ℝ}, l ≤ r → Real.log (r / a) - Real.log (l / a) = Real.log (r / l) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := fixed ℝ
          have q24 := @instSubHy._proof_1 ℝ Real.instSub (hlog (r / a)) (hlog (l / a))
          have q25 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv r a
          have q31 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv l a
          have q36 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv r l
          have q54 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q52 := (fun (q2 : ShelfModel.Sample → ℝ)
            (q3 : Rep q1 a q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q6 :); have q51 := (fun (q8 : Reidx q1)
            (q9 : ∀ (i : ShelfModel.Sample), 0 < q2 (q8.run i)) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q49 := (fun
            (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q8.stage l q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ l _ q10 q12 q11 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q13 :);
            have q48 := (fun (q15 : Reidx q8.stage) (q16 : ∀ (i : ShelfModel.Sample), q2 (q8.run (q15.run i)) ≤ q10 (q15.run i)) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ l _ (fun i => q10 (q15.run i))
            (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q11 q15) :); have q46 := (fun (q17 : ShelfModel.Sample → ℝ) (q18 : Rep q15.stage r q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ r _ q17 q19 q18 :);
            have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :); have q45 := (fun (q22 : Reidx q15.stage) (q23 : ∀ (i : ShelfModel.Sample), q10 (q15.run (q22.run i)) ≤ q17 (q22.run i)) =>
            have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ r _ (fun i => q17 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q18 q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i =>
            q2 (q8.run (q15.run (q22.run i)))) q26 (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q22) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (r / a) _ (fun i => q17 (q22.run i) / q2 (q8.run (q15.run (q22.run i))))
            (@Transfer.Prog.models_empty q22.stage) (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q27) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (r / a)) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
            (hlog (r / a)) _ (fun i => Real.log (q17 (q22.run i) / q2 (q8.run (q15.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q29 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ q31 _
            (@Transfer.Prog.models_push _ _ _ q4 _ a _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ l _ _ (@Transfer.Prog.models_empty q22.stage) (@Rep.reidx _ q4 _ l _ (Rep.reidx q11 q15) q22)) (Rep.reidx (Rep.reidx
            (Rep.reidx q3 q8) q15) q22)) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (l / a) _ (fun i => q10 (q15.run (q22.run i)) / q2 (q8.run (q15.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) q32 :);
            have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (l / a)) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog (l / a)) _ (fun i => Real.log (q10 (q15.run (q22.run i)) / q2 (q8.run (q15.run
            (q22.run i))))) q30 q34 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ l _ (fun i => q10 (q15.run (q22.run i))) q26 (Rep.reidx (Rep.reidx q11 q15) q22) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
            ℝ) q4 _ (r / l) _ (fun i => q17 (q22.run i) / q10 (q15.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q37) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1
            (r / l)) _ q38 :); have q40 := (Transfer.tr_eq _ _ _ (hlog (r / l)) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q35) q39 :); have q43 := (fun (q41 : ShelfModel.Sample) => q0 (q9 (q15.run (q22.run q41))) (q16 (q22.run q41))
            (q23 q41) :); (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q40 q43) :) :); (Transfer.dischargeProof _ _ _ y _ q21 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℝ) q46 :) :);
            (Transfer.dischargeProof _ _ _ x _ q14 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q49 :) :); (Transfer.dischargeProof _ _ _ this _ q7 q51 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q52 :)
          exact Transfer.doneClose _ _ q54); clear a l r h slice x y w plus neg s this; intro a this l x r y)
      rw [Real.log_div,Real.log_div,Real.log_div]
      · abel
      all_goals linarith
    have k := h.dim x y w
    rw [←g,mul_sub] at k
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 := z.toSettings
     let q3 := Scale.v q2.G
     let q4 := Chassis.unit z.toChassis
     let q5 := Scale.R.val (Obj.Sub.dim (Hom.range (P a r)) / q4)
     let q6 := Scale.R.val (Obj.Sub.dim (Hom.range (P a l)) / q4)
     let q7 := q5 - q6
     let q8 := Scale.R.val (Obj.Sub.dim (Hom.range (P l r)) / q4)
     have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q11 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q10 }
     let q12 := Tropic.Step.two q11
     let q13 := q7 - q8
     let q14 := Tropic.Step.one q11
     have q15 := Tropic.spot_intro q11 ({ base := 23, env := Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => Scale.R.val (Obj.Sub.dim (Hom.range (P l r)) / q4) - (d * hlog (r / a) - d * hlog (l / a))) (Tropic.fork q11 1
                                            (fun h => q14) fun h => q13)) (Tropic.fork q11 3 (fun h => q7) (Tropic.fork q11 4 (fun h => q6) fun h => q5))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => q8) (Tropic.fork q11 7 (fun h =>
       q5 - d * hlog (r / a)) fun h => d * hlog (r / a))) (Tropic.fork q11 9 (fun h => q6 - d * hlog (l / a)) (Tropic.fork q11 10 (fun h => d * hlog (l / a)) fun h => d * hlog (r / a) - d * hlog (l / a)))) }) 2 q13 23 rfl rfl
     have q16 := Tropic.spot_intro q11 ({ base := 23, env := Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => Scale.R.val (Obj.Sub.dim (Hom.range (P l r)) / q4) - (d * hlog (r / a) - d * hlog (l / a))) (Tropic.fork q11 1
                                            (fun h => q14) fun h => q13)) (Tropic.fork q11 3 (fun h => q7) (Tropic.fork q11 4 (fun h => q6) fun h => q5))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => q8) (Tropic.fork q11 7 (fun h =>
       q5 - d * hlog (r / a)) fun h => d * hlog (r / a))) (Tropic.fork q11 9 (fun h => q6 - d * hlog (l / a)) (Tropic.fork q11 10 (fun h => d * hlog (l / a)) fun h => d * hlog (r / a) - d * hlog (l / a)))) }) 6 q8 23 rfl rfl
     have q17 := Tropic.spot_intro q11 ({ base := 23, env := Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => Scale.R.val (Obj.Sub.dim (Hom.range (P l r)) / q4) - (d * hlog (r / a) - d * hlog (l / a))) (Tropic.fork q11 1
                                            (fun h => q14) fun h => q13)) (Tropic.fork q11 3 (fun h => q7) (Tropic.fork q11 4 (fun h => q6) fun h => q5))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => q8) (Tropic.fork q11 7 (fun h =>
       q5 - d * hlog (r / a)) fun h => d * hlog (r / a))) (Tropic.fork q11 9 (fun h => q6 - d * hlog (l / a)) (Tropic.fork q11 10 (fun h => d * hlog (l / a)) fun h => d * hlog (r / a) - d * hlog (l / a)))) }) 3 q7 23 rfl rfl
     have q18 := Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 (Tropic.Op.subRow q11 q7 q8)
     have q19 := Tropic.spot_intro q11 ({ base := 23, env := Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => Scale.R.val (Obj.Sub.dim (Hom.range (P l r)) / q4) - (d * hlog (r / a) - d * hlog (l / a))) (Tropic.fork q11 1
                                            (fun h => q14) fun h => q13)) (Tropic.fork q11 3 (fun h => q7) (Tropic.fork q11 4 (fun h => q6) fun h => q5))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => q8) (Tropic.fork q11 7 (fun h =>
       q5 - d * hlog (r / a)) fun h => d * hlog (r / a))) (Tropic.fork q11 9 (fun h => q6 - d * hlog (l / a)) (Tropic.fork q11 10 (fun h => d * hlog (l / a)) fun h => d * hlog (r / a) - d * hlog (l / a)))) }) 7 (q5 - d * hlog
       (r / a)) 23 rfl rfl
     have q20 := Tropic.spot_intro q11 ({ base := 23, env := Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => Scale.R.val (Obj.Sub.dim (Hom.range (P l r)) / q4) - (d * hlog (r / a) - d * hlog (l / a))) (Tropic.fork q11 1
                                            (fun h => q14) fun h => q13)) (Tropic.fork q11 3 (fun h => q7) (Tropic.fork q11 4 (fun h => q6) fun h => q5))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => q8) (Tropic.fork q11 7 (fun h =>
       q5 - d * hlog (r / a)) fun h => d * hlog (r / a))) (Tropic.fork q11 9 (fun h => q6 - d * hlog (l / a)) (Tropic.fork q11 10 (fun h => d * hlog (l / a)) fun h => d * hlog (r / a) - d * hlog (l / a)))) }) 8 (d * hlog (r / a)) 23 rfl rfl
     have q21 := Tropic.spot_intro q11 ({ base := 23, env := Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => Scale.R.val (Obj.Sub.dim (Hom.range (P l r)) / q4) - (d * hlog (r / a) - d * hlog (l / a))) (Tropic.fork q11 1
                                            (fun h => q14) fun h => q13)) (Tropic.fork q11 3 (fun h => q7) (Tropic.fork q11 4 (fun h => q6) fun h => q5))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => q8) (Tropic.fork q11 7 (fun h =>
       q5 - d * hlog (r / a)) fun h => d * hlog (r / a))) (Tropic.fork q11 9 (fun h => q6 - d * hlog (l / a)) (Tropic.fork q11 10 (fun h => d * hlog (l / a)) fun h => d * hlog (r / a) - d * hlog (l / a)))) }) 5 q5 23 rfl rfl
     have q22 := Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ q21 (Tropic.Op.subRow q11 q5 (d * hlog (r / a)))
     have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q22
     have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 _ _ (@Tropic.Lin.radd q11 _ q7 _ (@Tropic.spot_intro q11 _ 3 q7 23 rfl rfl) q6 _ (@Tropic.spot_intro q11 _ 4 q6 23 rfl rfl) q5 _ (@Tropic.spot_intro q11 _ 5 q5 23 rfl rfl)
       (@Tropic.Op.subRow q11 q5 q6))) _ q23
     have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 _ _ _ (@Tropic.spot_intro q11 _ 11 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q11 _ 10 _ 23 rfl rfl) _ _ q20 (@Tropic.Op.subRow q11 _ _)) _ (@Tropic.Lin.rzNeg q11 _ _
       (@Tropic.Lin.radd q11 _ _ _ (@Tropic.spot_intro q11 _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q11 _ 11 _ 23 rfl rfl) q8 _ q16 (@Tropic.Op.subRow q11 q8 _)))
     have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 _ _ (@Tropic.Lin.radd q11 _ _ _ (@Tropic.spot_intro q11 _ 9 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q11 _ 10 _ 23 rfl rfl) q6 _ (@Tropic.spot_intro q11 _ 4 q6 23 rfl rfl)
       (@Tropic.Op.subRow q11 q6 _))) _ q25
     have q27 := Tropic.Lin.ofZero _ _ false q13 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q26)
     have q31 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
     let q32 := q2.bar
     have q33 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q2.u) q32 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
     have q34 := Tropic.Step.cmp_link q11 (Scale.v q2.r) q32 q14 (And.left q31) (Tropic.Step.cmp_z _ _ _ _ q33)
     have q40 := Tropic.spot_intro q11 ({ base := 23, env := Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => Scale.R.val (Obj.Sub.dim (Hom.range (P l r)) / q4) - (d * hlog (r / a) - d * hlog (l / a))) (Tropic.fork q11 1
                                            (fun h => q14) fun h => q13)) (Tropic.fork q11 3 (fun h => q7) (Tropic.fork q11 4 (fun h => q6) fun h => q5))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => q8) (Tropic.fork q11 7 (fun h =>
       q5 - d * hlog (r / a)) fun h => d * hlog (r / a))) (Tropic.fork q11 9 (fun h => q6 - d * hlog (l / a)) (Tropic.fork q11 10 (fun h => d * hlog (l / a)) fun h => d * hlog (r / a) - d * hlog (l / a)))) }) 9 (q6 - d * hlog
       (l / a)) 23 rfl rfl
     have q41 := Tropic.spot_intro q11 ({ base := 23, env := Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => Scale.R.val (Obj.Sub.dim (Hom.range (P l r)) / q4) - (d * hlog (r / a) - d * hlog (l / a))) (Tropic.fork q11 1
                                            (fun h => q14) fun h => q13)) (Tropic.fork q11 3 (fun h => q7) (Tropic.fork q11 4 (fun h => q6) fun h => q5))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => q8) (Tropic.fork q11 7 (fun h =>
       q5 - d * hlog (r / a)) fun h => d * hlog (r / a))) (Tropic.fork q11 9 (fun h => q6 - d * hlog (l / a)) (Tropic.fork q11 10 (fun h => d * hlog (l / a)) fun h => d * hlog (r / a) - d * hlog (l / a)))) }) 1 q14 23 rfl rfl
     have q42 := @dim qi1 _ qi2 _ _ _ _ _ _ _ _ _ _ h (@le_rfl (NSA.Obj.El (fixed ℝ)) instPreorderHy a) x (LE.le.trans y w)
     have q43 := @Iff.mp _ (¬Tropic.Cmp q11 q3 q14 (q6 - d * hlog (l / a))) (@Iff.refl _) q42
     have q45 := Tropic.checked q11 ({ base := 23, env := Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => Scale.R.val (Obj.Sub.dim (Hom.range (P l r)) / q4) - (d * hlog (r / a) - d * hlog (l / a))) (Tropic.fork q11 1
                                         (fun h => q14) fun h => q13)) (Tropic.fork q11 3 (fun h => q7) (Tropic.fork q11 4 (fun h => q6) fun h => q5))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => q8) (Tropic.fork q11 7 (fun h =>
       q5 - d * hlog (r / a)) fun h => d * hlog (r / a))) (Tropic.fork q11 9 (fun h => q6 - d * hlog (l / a)) (Tropic.fork q11 10 (fun h => d * hlog (l / a)) fun h => d * hlog (r / a) - d * hlog (l / a)))) }) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
     have q48 := Tropic.spot_intro q11 ({ base := 23, env := Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => Scale.R.val (Obj.Sub.dim (Hom.range (P l r)) / q4) - (d * hlog (r / a) - d * hlog (l / a))) (Tropic.fork q11 1
                                            (fun h => q14) fun h => q13)) (Tropic.fork q11 3 (fun h => q7) (Tropic.fork q11 4 (fun h => q6) fun h => q5))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => q8) (Tropic.fork q11 7 (fun h =>
       q5 - d * hlog (r / a)) fun h => d * hlog (r / a))) (Tropic.fork q11 9 (fun h => q6 - d * hlog (l / a)) (Tropic.fork q11 10 (fun h => d * hlog (l / a)) fun h => d * hlog (r / a) - d * hlog (l / a)))) }) 0 (Scale.R.val (Obj.Sub.dim
       (Hom.range (P l r)) / q4) - (d * hlog (r / a) - d * hlog (l / a))) 23 rfl rfl
     have q53 := @Iff.mp _ (¬Tropic.Cmp q11 q3 q14 (Scale.R.val (Obj.Sub.dim (Hom.range (P l r)) / q4) - (d * hlog (r / a) - d * hlog (l / a)))) (@Iff.refl _) k
     have q55 := Tropic.checked q11 ({ base := 23, env := Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => Scale.R.val (Obj.Sub.dim (Hom.range (P l r)) / q4) - (d * hlog (r / a) - d * hlog (l / a))) (Tropic.fork q11 1
                                         (fun h => q14) fun h => q13)) (Tropic.fork q11 3 (fun h => q7) (Tropic.fork q11 4 (fun h => q6) fun h => q5))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => q8) (Tropic.fork q11 7 (fun h =>
       q5 - d * hlog (r / a)) fun h => d * hlog (r / a))) (Tropic.fork q11 9 (fun h => q6 - d * hlog (l / a)) (Tropic.fork q11 10 (fun h => d * hlog (l / a)) fun h => d * hlog (r / a) - d * hlog (l / a)))) }) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
     have q57 := fun (q1 : ¬AlmostEq q3 q7 q8) => have q30 := (fun (q29 : ¬Tropic.Cmp q11 q3 q14 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q34 :);
       have q37 := (fun (q28 : Tropic.Cmp q11 q12 q13 (q5 - d * hlog (r / a))) => have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ (@Tropic.spot_intro q11 _ 1 q14 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
       (@dim qi1 z qi2 p X K L P a b d a r h (@le_rfl _ _ a) (@LE.le.trans _ _ a l r x y) w)) (Tropic.Step.cmp_link _ _ _ _ q28 q35) _ (@Tropic.Mag.plus q11 _ q3 _ (@Tropic.Mag.weak q11 _ q3 q3 q14 _
       (@Tropic.spot_intro q11 _ 1 q14 23 rfl rfl) q13 _ q15 (Classical.byContradiction q30) q34 (@Tropic.Mag.rootMark q11 q3)) _ (@Tropic.Mag.weak q11 _ q3 q12 q13 _ q15 _ _ q19 q28 q35 (@Tropic.Mag.twoMark q11 q3)))
       (@Tropic.checked q11 _ _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q36 :) :); have q38 := (Tropic.Lin.plus _ _ _ _ _ q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q19 q37) :);
       have q47 := (fun (q39 : Tropic.Cmp q11 q12 q13 (q6 - d * hlog (l / a))) => have q44 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q11 _ q3 q3 q14 _ q41 q13 _ q15 (Classical.byContradiction q30) q34 (@Tropic.Mag.rootMark q11 q3)) _
       (@Tropic.Mag.weak q11 _ q3 q12 q13 _ q15 _ _ q40 q39 q35 (@Tropic.Mag.twoMark q11 q3)) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q41 q43 (Tropic.Step.cmp_link _ _ _ _ q39 q35) _ q44 q45 :);
       (Tropic.Mag.finish _ _ q46 :) :); have q51 := (fun (q9 : ¬Tropic.Cmp q11 q12 q13 (Scale.R.val (Obj.Sub.dim (Hom.range (P l r)) / q4) - (d * hlog (r / a) - d * hlog (l / a)))) => have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 23 9)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q40 q47) (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q48 q9) :); (Tropic.Lin.finish q11
       ({ base := 23, env := Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => Scale.R.val (Obj.Sub.dim (Hom.range (P l r)) / q4) - (d * hlog (r / a) - d * hlog (l / a))) (Tropic.fork q11 1 (fun h => q14) fun h => q13))
            (Tropic.fork q11 3 (fun h => q7) (Tropic.fork q11 4 (fun h => q6) fun h => q5))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => q8) (Tropic.fork q11 7 (fun h => q5 - d * hlog (r / a)) fun h => d * hlog (r / a)))
       (Tropic.fork q11 9 (fun h => q6 - d * hlog (l / a)) (Tropic.fork q11 10 (fun h => d * hlog (l / a)) fun h => d * hlog (r / a) - d * hlog (l / a)))) }) false q13 true (Tropic.Pack.spot (Nat.pow 23 2))
       (@Tropic.spot_intro q11 _ 2 q13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot
       (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 11)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 0))))
       (Tropic.Lin.plus _ _ _ _ _ q38 _ q49) 0 (@Tropic.checked q11 _ _ 23 rfl rfl) q35 :) :); have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) q35 :); have q54 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.weak q11 _ q3 q3 q14 _ q41 q13 _ q15 (Classical.byContradiction q30) q34 (@Tropic.Mag.rootMark q11 q3)) _ (@Tropic.Mag.weak q11 _ q3 q12 q13 _ q15 _ _ q48 (Classical.byContradiction q51) q35
       (@Tropic.Mag.twoMark q11 q3)) :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q41 q53 q52 _ q54 q55 :); (Tropic.Mag.finish _ _ q56 :)
     exact Classical.byContradiction q57)

end Rainbow

end Boat
end OAI.NumberTheory.RankCircuits.Square
