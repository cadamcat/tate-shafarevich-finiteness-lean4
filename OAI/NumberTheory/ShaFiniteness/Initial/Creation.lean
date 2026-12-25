-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Fits
public import OAI.NumberTheory.ShaFiniteness.Initial.RiseUnram
public import OAI.NumberTheory.ShaFiniteness.Initial.BriefChange
public import OAI.NumberTheory.ShaFiniteness.Initial.WarmRange
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Shrink
public import OAI.NumberTheory.RankCircuits.Place.API
public import OAI.NumberTheory.RankCircuits.Square.STA.Paint
public import OAI.NumberTheory.ShaFiniteness.FS.Full

/-!
# Realization of slot tiles

Use the portal on the separated slots, keeping their footprints
independent of the width. Then realize the canonical sublattices by
short shrink.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)


namespace Port
variable (u : Port) (s : Stamp)

abbrev canSlot (w : ℝ) := u.z.slot (lip s) (std w) .canon
abbrev sepSlot (w : ℝ) := u.z.slot (lip s) (std w) .sep
abbrev turn (p) := u.z.changeY (lip s) p .canon .sep

theorem short (w) : RC.ShortShrink (u.sepSlot s w) (u.canSlot s w) (u.turn s) := by
  have hs := u.lip_live s
  have fin : Set.Finite {p | ¬ Unram u.d.K p} := cofinite_unram u.d.K
  refine .mk' (u.z.slot_shrink hs _ u.z.worn_canon u.z.worn_sep (u.z.under_sep _))
    (u.brief_changeY s) fin.toFinset ?_
  intro p hp k
  rcases u.escape p with ⟨q,n,e⟩|h
  · exact (k q (fin.mem_toFinset.mpr n) e).elim
  have has : u.z.Has p := u.z.roof.pays_subset hp
  have e := u.z.changeY_comp hs has u.z.valid_sep u.z.valid_canon u.z.valid_sep
    (u.fade _ _ h) (u.z.under_sep _ p has)
  rw [u.z.changeY_self hs has u.z.valid_sep] at e
  apply Hom.Surjective.range
  intro _ a
  refine ⟨u.z.changeY (lip s) p .sep .canon a, ?_⟩
  have z := Hom.congr e a
  erw [Hom.comp_apply, Hom.id_apply] at z
  exact z

theorem fits_sep (w) : RC.Fits (u.sepSlot s w) :=
  (u.fits_can s w).larger u.rc (u.short s w)

set_option maxHeartbeats 4000000 in
theorem cost {A B : u.W.Bundle} (w w') (l : u.rc.Link (u.canSlot s w) A)
    (m : u.rc.Link (u.canSlot s w') B) :
    A.Fee B (l.cold.map m.cold (Hom.id _)) (max (w-w') 0 * s.nu) := by
  have b := (u.z.slot_price_width (u.lip_live s) (x := std w) (y := std w')
    (by (set_option backward.isDefEq.respectTransparency false in
         let q2 := (Play.z u.toPlay).toSettings
         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
         let q6 := ScaleSeq.Slack 600000000
         have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@ScaleSeq.Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q3)
         have q9 := Tropic.Step.cmp_link q5 (Scale.v q2.G) q6 (Tropic.Step.one q5) (@And.right _ _ (@ScaleSeq.SlackS_cmp _)) q8
         have q10 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std w }) 0 (Tropic.Step.one q5) 5 rfl rfl
         have q11 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std w }) 1 (std w) 5 rfl rfl
         have q14 := Tropic.checked q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std w }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
         have q16 := fun (q1 : ¬Scale.Mod q2.u (std w)) => have q12 := (Tropic.Step.cmp_z q5 (Scale.v q2.u) (std w) (Tropic.Step.one q5) q1 :); have q13 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ q11 _ _ q10 (And.left
           (trop_std w)) q12 (Tropic.Mag.twoMark q5 (Scale.v q2.u)) :); have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q11 q1 q9 _ q13 q14 :); (Tropic.Mag.finish _ _ q15 :)
         exact Classical.byContradiction q16)) (by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 := (Play.z u.toPlay).toSettings
                                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                    let q6 := ScaleSeq.Slack 600000000
                                                    have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _
                                                      (@ScaleSeq.Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q3)
                                                    have q9 := Tropic.Step.cmp_link q5 (Scale.v q2.G) q6 (Tropic.Step.one q5) (@And.right _ _ (@ScaleSeq.SlackS_cmp _)) q8
                                                    have q10 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std w' }) 0 (Tropic.Step.one q5) 5 rfl rfl
                                                    have q11 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std w' }) 1 (std w') 5 rfl rfl
                                                    have q14 := Tropic.checked q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std w' }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                                    have q16 := fun (q1 : ¬Scale.Mod q2.u (std w')) => have q12 := (Tropic.Step.cmp_z q5 (Scale.v q2.u) (std w') (Tropic.Step.one q5) q1 :); have q13 := (Tropic.Mag.weak _ _ _
                                                      (Tropic.Step.two q5) _ _ q11 _ _ q10 (And.left (trop_std w')) q12 (Tropic.Mag.twoMark q5 (Scale.v q2.u)) :); have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q11 q1 q9 _ q13 q14 :);
                                                      (Tropic.Mag.finish _ _ q15 :)
                                                    exact Classical.byContradiction q16)) u.z.worn_canon).pole
  rw [Play.lip_nu, max_comm, show max (std w - std w' : ℝˢ) 0 * std s.nu =
    std (max (w-w') 0 * s.nu) by (suffices q0 : max (w - w') 0 * Stamp.nu s = max (w - w') 0 * Stamp.nu s from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     let q1 := std w - std w'
                                     have q2 := @instMulHy._proof_1 ℝ Real.instMul (max q1 0) (std (Stamp.nu s))
                                     have q3 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                     have q4 := @instSubHy._proof_1 ℝ Real.instSub (std w) (std w')
                                     have q5 := Transfer.Prog.rep_read _ _ _ _ _ q4 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q3 (@Transfer.tr_std _ ℝ w)) (@Transfer.tr_std _ ℝ w'))
                                     have q6 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q1 _ (fun i => w - w') q3 q5
                                     have q7 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q6 (@Transfer.tr_std ShelfModel.Stage.first ℝ 0)
                                     have q8 := Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax q1 0) _ q7
                                     have q9 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (max q1 0) _ (fun i => max (w - w') 0) q3 q8
                                     have q10 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Stamp.nu s)
                                     have q11 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std (Stamp.nu s)) _ (fun i => Stamp.nu s) q9 q10
                                     have q12 := @Transfer.tr_std ShelfModel.Stage.first ℝ (max (w - w') 0 * Stamp.nu s)
                                     have q13 := Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q2 _ q11) q12
                                     exact Transfer.finish _ _ q13 (fun (q14 : ShelfModel.Sample) => q0))); rfl] at b
  unfold canSlot at *
  exact l.fee m _ (by (set_option backward.isDefEq.respectTransparency false in
                       let q2 := (Dock.station u.dock).toSettings
                       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       let q4 := (Play.z u.toPlay).toSheets
                       let q5 := Curve.Bundle.pole (Station.slot (Play.z u.toPlay) (lip s) (std w) Swatch.canon) (Station.slot (Play.z u.toPlay) (lip s) (std w') Swatch.canon) (Hom.id (Sheets.X q4 (lip s)))
                       let q6 := Scale.ofReal q2.G (max (w - w') 0 * Stamp.nu s)
                       let q8 := q5 - q6
                       have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
                       let q12 := Tropic.Step.one q11
                       let q13 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q8) (@Scale.R.val q2.G 0)
                       have q15 := @Nat.le_of_ble_eq_true (Nat.succ 200000000) 300000000 rfl
                       have q16 := @Iff.mp _ (¬Tropic.Cmp q11 (ScaleSeq.Q 200000000) (ScaleSeq.Q 300000000) q12) (@Iff.refl _) (ScaleSeq.Q_gap q15)
                       let q17 := q4.toSettings
                       have q18 := Tropic.Step.cmp_link q11 q17.bar (ScaleSeq.Q 300000000) q12 (@And.right _ _ (@ScaleSeq.QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q16)
                       let q19 := Tropic.Step.cost q11 2
                       let q20 : (Tropic.Basis q11) := { base := nat_lit 7, env := Tropic.fork q11 (nat_lit 1) (Tropic.fork q11 (nat_lit 0) (fun (h : ℕ) => q19) fun (h : ℕ) => q12) (Tropic.fork q11 (nat_lit 2) (fun (h : ℕ) => OfNat.ofNat
                         (nat_lit 2)) fun (h : ℕ) => q13) }
                       have q21 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q20 1 q12 7 rfl rfl)
                       let q22 := Scale.v q17.u
                       have q23 := Tropic.Mag.ofUnit _ _ q22 _ (Tropic.Mag.negUnit _ _ _ q21)
                       let q25 := Tropic.Step.two q11
                       have q28 := fun (q26 : Tropic.Good q11 false false q19) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q26)
                       have q36 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q20 2 2 7 rfl rfl) _ _ (Tropic.spot_intro q11 q20 1 q12 7 rfl rfl) _ _ (Tropic.Op.castRow q11 2)
                       have q37 := Tropic.Lin.ofZero q11 q20 true 2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 2))))
                         (Tropic.Lin.rzNeg _ _ _ q36)
                       have q41 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q11 2)
                       have q43 := fun (q35 : ¬Tropic.Cmp q11 q25 2 q12) => have q38 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q20 1 q12 7 rfl rfl) q35 :); have q39 := (Tropic.Lin.times q11 q20 true 2
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q38 2 :); have q40 := (Tropic.Lin.plus q11 q20 true 2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 2)) 1) (Tropic.Pack.swap
                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 2)))) q37 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) 2) q39 :);
                         (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro q11 q20 2 2 7 rfl rfl) _ q40 0 (@Tropic.checked q11 q20 _ 7 rfl rfl) q41 :)
                       have q46 := fun (q44 : Tropic.Good q11 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q11 2) (Tropic.Step.of_zero _ _ true q44)
                       have q47 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q20 2 2 7 rfl rfl) _ _ (Tropic.spot_intro q11 q20 1 q12 7 rfl rfl) (Classical.byContradiction q43) q46 (Tropic.Mag.twoMark q11 q22)
                       have q51 := @Iff.mp _ (¬Tropic.Cmp q11 q22 q12 q13) (@Iff.refl _) b
                       have q52 := Tropic.checked q11 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                       have q54 := fun (q1 : ¬AlmostLE 2 q5 q6) => have q9 := (fun (q7 : ¬Grow 2 1 (max q8 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q7) :); have q14 := (@Iff.mp _ (Tropic.Cmp q11 2 q12 q13) (@RTrop.grow _ _ _ _)
                         (Classical.byContradiction q9) :); have q33 := (fun (q24 : Tropic.Cmp q11 q25 q19 q12) => have q29 := (Tropic.Mag.weak q11 q20 q22 q25 q19 (Tropic.Pack.spot (Nat.pow 7 0))
                         (Tropic.spot_intro q11 q20 0 q19 7 rfl rfl) q12 (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro q11 q20 1 q12 7 rfl rfl) q24 q28 (Tropic.Mag.twoMark q11 q22) :); have q30 := (Tropic.Mag.forceMark _ _ _ _ _
                         (Tropic.spot_intro q11 q20 0 q19 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q23 _ q29) (@Tropic.checked q11 q20 _ 7 rfl rfl) :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q20 1 q12 7 rfl rfl) _ _
                         (Tropic.spot_intro q11 q20 3 q13 7 rfl rfl) q14 q18 q30 :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q20 3 q13 7 rfl rfl) _ _ (Tropic.spot_intro q11 q20 1 q12 7 rfl rfl) (@Iff.mp _ _
                         (@Iff.refl _) b) (Tropic.Step.cmp_link _ _ _ _ q14 q18) _ q31 (@Tropic.checked q11 q20 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q32 :) :); have q34 := (Tropic.Mag.weak q11 q20 q22 q25 q19 (Tropic.Pack.spot
                         (Nat.pow 7 0)) (Tropic.spot_intro q11 q20 0 q19 7 rfl rfl) 2 (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q11 q20 2 2 7 rfl rfl) (Tropic.Step.cost_ub _ _ q33) q28 (Tropic.Mag.twoMark q11 q22) :);
                         have q48 := (Tropic.Mag.plus _ _ _ _ q23 _ (Tropic.Mag.plus _ _ _ _ q34 _ q47) :); have q49 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q11 _ 0 _ 7 rfl rfl) _ q48 (@Tropic.checked q11 q20 _ 7 rfl rfl) :);
                         have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q20 1 q12 7 rfl rfl) _ _ (Tropic.spot_intro q11 q20 3 q13 7 rfl rfl) q14 q18 q49 :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _
                         (Tropic.spot_intro q11 q20 3 q13 7 rfl rfl) _ _ (Tropic.spot_intro q11 q20 1 q12 7 rfl rfl) q51 (Tropic.Step.cmp_link _ _ _ _ q14 q18) _ q50 q52 :); (Tropic.Mag.finish _ _ q53 :)
                       exact Classical.byContradiction q54))

theorem depth {A : u.W.Bundle} (l : u.rc.Link (u.sepSlot s 0) A) (v) :
    (A.base v).down (s.ram u.d v.1) ≤ l.shrinkBases (u.turn s) v := by
  apply Tile.down_le
  intro w h
  rw [← l.base v, ← RC.Heat.Link.base_down _ ((s.ram_nonneg ..).trans h.le)]
  apply RC.Heat.Link.lat_le _ (RC.brief_rollIm _ (HasSt.ofReal _ _).bdd)
  rw [← Scale.res_std]
  exact u.range_changeY s v.1 h

def seedAt {F : u.W.Face} (a : u.rc.Seed (u.sepSlot s 0) F) (w) :
    u.rc.Seed (u.sepSlot s w) F where
  cold := a.cold
  hot := a.hot
  fits := u.fits_sep s w
  base := a.base
  red v U := by
    have e : (u.sepSlot s w).red (std v.1) = (u.sepSlot s 0).red (std v.1) :=
      (u.z.slot_red (M := .sep) (u.lip_live s) (u.has v.1) _ u.z.valid_sep).trans
        (u.z.slot_red (M := .sep) (u.lip_live s) (u.has v.1) _ u.z.valid_sep).symm
    rw [e]; exact fun {_ _} b c => a.red v U b c

theorem tile_of_seed {F : u.W.Face} (a : u.rc.Seed (u.sepSlot s 0) F) :
    Nonempty (Tile u s) := by
  let l w := u.rc.link (u.seedAt s a w)
  let B w := (l w).shrunk (u.short s w)
  let m w := (l w).shrink (u.short s w)
  refine ⟨{
    toFace := (B 0).face
    coat := fun w => (B w).coat
    enf := F.base
    near := ((l 0).shrink_near (u.short s 0)).mono (fun _ h => h.symm)
    le_enf := ?_
    ram := u.depth s (l 0)
    fee_id := ?_
    cold := a.cold
    hot := (m 0).hot
    deep := a.hot
    changeY := (l 0).shrink_map (u.short s 0)
    can_wire := fun w => ⟨m w,rfl,rfl⟩
    sep_wire := fun w => ⟨l w,rfl,rfl⟩
  }⟩
  · intro v
    rw [← a.base v]
    exact (a.hot v).lat_le_base (u.brief_changeY s v.1)
  · intro w w'
    change (B w).Fee (B w') F.obj.id _
    rw [← a.cold.map_id]
    exact u.cost s w w' (m w) (m w')

theorem has_tile : Nonempty (Tile u s) :=
  u.tile_of_seed s (u.rc.origin _ (u.fits_sep s 0))

end Port

theorem Play.world [RCPortalTheory] (u : Play) : ∃ v : World, v.toPlay = u := by
  obtain ⟨v,rfl⟩ := u.port
  exact ⟨⟨v, fun s => Classical.choice (v.has_tile s)⟩,rfl⟩

end OAI.NumberTheory.ShaFiniteness.Init
