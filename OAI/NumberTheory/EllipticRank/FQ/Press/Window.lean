-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FQ.Press.Context
public import OAI.NumberTheory.EllipticRank.FQ.Press.Reads

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
set_option synthInstance.maxSize 4096

def Window (F : Frame) (c : Ctx F.C.tokens.Sym) (w : Oracle.World) :=
  ∃ m : F.toPalette.Menu, Inv.Palette.Prices F.extra m (F.reader.table w) ∧
    m.fits c.toSlotList ∧
    (∀ i, ∃ t ∈ m.keys, c.slot i = .key t)

theorem Window.db {F : Frame} {c} {w} (h : Window F c w) :
    Db.Local (F.reader.table w) c (F.s.M : ℝ)⁻¹ :=
  let ⟨_,p,e,_⟩ := h
  p.supports c e

variable {z : Input} {c : Stage z}

def window (c : Stage z) (w : Oracle.Worlds) := Transfer.Prog.readProp ((_ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Oracle.World) (fun ρ => Window (delta% (delta% (delta% ρ.1).1).2)
  (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => Oracle.World) Oracle.Worlds (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
  Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) c) w)

theorem Stage.Sound.pure (h : c.Sound) :
    (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => ∀ (i : (delta% ρ.2).I), ∃ t, Inv.Palette.Good
       (delta% (delta% ρ.1).2).toPalette t ∧ (delta% ρ.2).slot i = Catalog.Slot.key t) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (contexts z)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) c)) := by
  have e (i : c.idx) : ∃ t : Tok z, t.Good ∧ c.atSlot i = t.slot := by
    obtain ⟨t,u,v⟩ := h.awake i; exact ⟨t,u.good,v⟩
  (suffices q0 : ∀ (capture : Frame) {c : Ctx (Catalog.Sym
     (Catalog.tokens capture.C))}, (∀ (i : c.I), ∃ t, Inv.Palette.Good capture.toPalette t ∧ c.slot i = Catalog.Slot.key t) → ∀ (i : c.I), ∃ t, Inv.Palette.Good capture.toPalette t ∧ c.slot i = Catalog.Slot.key t from (by
      set_option backward.isDefEq.respectTransparency false in
      have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q38 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2
        (q4.run i)).C))) (q6 : Rep q4.stage c q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q8 :); have q28 := (fun (q10 : Obj.El (idx c))
        (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → (q5 (q11.run i)).I) (q13 : Rep q11.stage q10 q12) => have q26 := (fun (q14 : Tok z) (q15 : Reidx q11.stage) (q16 : (i : ShelfModel.Sample) → Catalog.Tok (q2 (q4.run (q11.run
        (q15.run i)))).C) (q17 : Rep q15.stage q14 q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q4) q11) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Catalog.Tok ρ.2.C) (toks z) _ q14 _ q16 q18 q17 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Inv.Palette.Good ρ.1.2.toPalette ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ (fun i => q5 (q11.run (q15.run i))) q18 (@Rep.reidx _ _ _ c _
        (@Rep.reidx _ _ _ c q5 q6 q11) q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.I) (idx c) _ q10 _ (fun i => q12 (q15.run i)) q21 (Rep.reidx q13 q15) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
        (@atSlot._proof_1 z c q10) _ q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@Tok.slot._proof_1 z q14) _ q19 :); have q25 := (Transfer.tr_eq _ _ (atSlot c q10) (Tok.slot q14) _ _ q23 q24 :); (Transfer.tr_and
        (Tok.Good q14) _ _ _ q20 q25 :) :); (Transfer.tr_ex (toks z) _ (fun t => Tok.Good t ∧ atSlot c q10 = Tok.slot t) (fun i t => Inv.Palette.Good (q2 (q4.run (q11.run i))).toPalette t ∧ (q5 (q11.run i)).slot
        (q12 i) = Catalog.Slot.key t) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q4) q11))) q26 :) :);
        have q29 := (@Transfer.tr_all q4.stage (idx c) (fun i => (q5 i).I) (fun i => ∃ t, Tok.Good t ∧ atSlot c i = Tok.slot t) (fun i i_1 => ∃ t, Inv.Palette.Good (q2
        (q4.run i)).toPalette t ∧ (q5 i).slot i_1 = Catalog.Slot.key t) q9 q28 :); have q37 := (fun (q30 : Reidx q4.stage) (q31 : ∀ (i : ShelfModel.Sample) (i_1 : (q5 (q30.run i)).I), ∃ t, Inv.Palette.Good (q2 (q4.run
        (q30.run i))).toPalette t ∧ (q5 (q30.run i)).slot i_1 = Catalog.Slot.key t) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q30.run i)))
        (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx q3 q4) q30) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ (fun i => q5 (q30.run i)) q32
        (@Rep.reidx _ _ _ c q5 q6 q30) :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : ρ.2.I), ∃ t, Inv.Palette.Good ρ.1.2.toPalette t ∧ ρ.2.slot i = Catalog.Slot.key t) _ _ q33 :); have q36 := (Transfer.finish _ _ q34 (fun
        (q35 : ShelfModel.Sample) => q0 _ (q31 q35)) :); (Transfer.doneBase q30.stage _ q36 :) :); (Transfer.dischargeProof _ _ _ e _ q29 q37 :) :); (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q40 :)
      exact Transfer.doneClose _ _ q42); clear c pure h e; intro capture c e); exact e

theorem Stage.Sound.size (h : c.Sound) :
    (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => Fintype.card (delta% ρ.2).I ≤ (delta% (delta% ρ.1).2).s.M ∧ SlotList.size
       (delta% ρ.2).toSlotList ≤ (delta% (delta% ρ.1).2).s.M ^ 5) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
      (fixed Frame) Transfer.Prog.empty (delta% z.2)) c)) := by
  have a : (hcard c.idx : ℝˢ) ≤ z.M := by (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                           let q4 := Input.Gbig z
                                           let q5 := Tropic.Step.one q3
                                           have q6 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v z.G) q4 q5) (@Iff.refl _) (And.left (@And.right _ _ (@Input.g_size z)))
                                           have q9 := fun (q7 : Tropic.Good q3 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                                           have q11 := Tropic.Op.subRow q3 (hnatCast (hcard (idx c))) (Input.M z)
                                           have q12 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => hnatCast (hcard (idx c)))) (Tropic.fork q3 3
                                             (fun h => Tropic.Op.sub q3 (hnatCast (hcard (idx c))) (Input.M z)) (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) 3 (Tropic.Op.sub q3 (hnatCast (hcard
                                             (idx c))) (Input.M z)) 11 rfl rfl
                                           have q13 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => hnatCast (hcard (idx c)))) (Tropic.fork q3 3
                                             (fun h => Tropic.Op.sub q3 (hnatCast (hcard (idx c))) (Input.M z)) (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) 4 (Input.M z) 11 rfl rfl
                                           have q14 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => hnatCast (hcard (idx c)))) (Tropic.fork q3 3
                                             (fun h => Tropic.Op.sub q3 (hnatCast (hcard (idx c))) (Input.M z)) (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) 2 (hnatCast (hcard (idx c))) 11 rfl rfl
                                           have q15 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 q11)
                                           have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 5 _ 11 rfl rfl) _ _ q13 _ _ (@Tropic.spot_intro q3 _ 1 q4 11 rfl rfl) (Tropic.Op.subRow q3 q4 (Input.M z))
                                           have q17 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
                                           have q23 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 q4 (Input.M z))) (Tropic.Op.leSub q3 q4 (Input.M z)) (And.right (@And.right _ _ (@Input.g_size z)))
                                           have q24 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => hnatCast (hcard (idx c)))) (Tropic.fork q3 3
                                             (fun h => Tropic.Op.sub q3 (hnatCast (hcard (idx c))) (Input.M z)) (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) 5 (Tropic.Op.sub q3 q4
                                             (Input.M z)) 11 rfl rfl
                                           have q28 := fun (q26 : Tropic.Good q3 true true q4) => have q27 := (Tropic.Step.sign_zero q3 q4 (@And.left _ _ (@Input.g_size z)) q26 :); (Tropic.Step.cmp_z _ _ _ _ q6 q27 :)
                                           have q32 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => hnatCast (hcard (idx c)))) (Tropic.fork q3 3
                                             (fun h => Tropic.Op.sub q3 (hnatCast (hcard (idx c))) (Input.M z)) (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) 0 q5 11 rfl rfl
                                           have q35 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => hnatCast (hcard (idx c)))) (Tropic.fork q3 3
                                             (fun h => Tropic.Op.sub q3 (hnatCast (hcard (idx c))) (Input.M z)) (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) 1 q4 11 rfl rfl
                                           have q36 := Tropic.checked q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => hnatCast (hcard (idx c)))) (Tropic.fork q3 3 (fun h =>
                                             Tropic.Op.sub q3 (hnatCast (hcard (idx c))) (Input.M z)) (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                                           have q38 := fun (q1 : ¬hnatCast (hcard (idx c)) ≤ Input.M z) => have q21 := (fun (q19 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (hnatCast (hcard (idx c))) (Input.M z))) => q1 (@Iff.mpr _ _
                                             (@Tropic.Op.leSub q3 _ _) (@Tropic.Step.sign_cover q3 _ q19)) :); have q22 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q12 (Classical.byContradiction q21) :); have q25 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.spot (Nat.pow 11 3)) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q24 q23) :); have q30 := (fun (q10 : ¬Tropic.Cmp q3
                                             (Tropic.Step.two q3) q4 (hnatCast (hcard (idx c)))) => have q18 := (Tropic.Lin.plus _ _ _ _ _ q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                             (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q10) :); (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => hnatCast
                                                                                                                             (hcard (idx c)))) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (hnatCast (hcard (idx c))) (Input.M z))
                                             (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q3 _ 1 q4 11 rfl rfl) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                                             (Tropic.Lin.plus _ _ _ _ _ q18 _ q25) 0 (@Tropic.checked q3 _ _ 11 rfl rfl) q28 :) :); have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q6) :);
                                             have q33 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q32 (@Scale.Small.mod _ _ (small h)) q31 (Tropic.Mag.rootMark q3 (Scale.v z.G)) :); have q34 := (Tropic.Mag.plus _ _ _ _ q33 _
                                             (@Tropic.Mag.weak q3 _ _ _ q4 _ (@Tropic.spot_intro q3 _ 1 q4 11 rfl rfl) _ _ q14 (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q6) (@Tropic.Mag.twoMark q3 _)) :);
                                             have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q35 q6 q9 _ q34 q36 :); (Tropic.Mag.finish _ _ q37 :)
                                           exact Classical.byContradiction q38)
  have b : z.M ≤ z.M ^ 5 := by (set_option backward.isDefEq.respectTransparency false in
                                let q2 := Input.M z ^ 5
                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                let q5 := Input.Gbig z
                                let q6 := Tropic.Step.one q4
                                have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.G) q5 q6) (@Iff.refl _) (And.left (@And.right _ _ (@Input.g_size z)))
                                have q10 := fun (q8 : Tropic.Good q4 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                                let q11 : (Tropic.Basis q4) := { base := 29, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Input.M z)) (Tropic.fork q4 3 (fun h => q2) (Tropic.fork q4 4
                                  (fun h => Tropic.Op.sub q4 q5 (Input.M z)) fun h => Tropic.Op.sub q4 (Input.M z) q2)) }
                                have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q11 0 q6 29 rfl rfl)
                                have q13 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v z.G) _ q12) 4
                                have q14 := Tropic.spot_intro q4 q11 2 (Input.M z) 29 rfl rfl
                                have q16 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q5 (Input.M z))) (Tropic.Op.leSub q4 q5 (Input.M z)) (And.right (@And.right _ _ (@Input.g_size z)))
                                have q17 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro q4 q11 4 _ 29 rfl rfl) q16
                                have q22 := fun (q20 : Tropic.Good q4 true true q5) => have q21 := (Tropic.Step.sign_zero q4 q5 (@And.left _ _ (@Input.g_size z)) q20 :); (Tropic.Step.cmp_z _ _ _ _ q7 q21 :)
                                have q24 := fun (q15 : ¬Tropic.Promo q4 true q5 (Input.M z)) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q15)
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q17 :); have q19 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q11 _ q5 _ (@Tropic.Lin.radd q4 q11 _ _
                                  (@Tropic.spot_intro q4 q11 4 _ 29 rfl rfl) _ _ q14 q5 _ (Tropic.spot_intro q4 q11 1 q5 29 rfl rfl) (@Tropic.Op.subRow q4 q5 _))) _ q18 :);
                                  (Tropic.Lin.finish q4 q11 true q5 true (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.spot_intro q4 q11 1 q5 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4))
                                     (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 29 4))))) q19 0 (@Tropic.checked q4 q11 _ 29 rfl rfl) q22 :)
                                have q25 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q24)
                                let q26 := Tropic.Step.two q4
                                have q27 := Tropic.Step.cmp_link _ q26 _ _ q25 (Tropic.Step.cmp_z _ _ _ _ q7)
                                have q28 := Tropic.Mag.ofPow _ _ _ _ q14 _ _ (Tropic.spot_intro q4 q11 3 q2 29 rfl rfl) _ rfl q27
                                have q29 := Tropic.Mag.ofUnit _ _ (Scale.v z.G) _ (Tropic.Mag.negUnit _ _ _ q28)
                                have q31 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 5 _ 29 rfl rfl) q2 _ (Tropic.spot_intro q4 q11 3 q2 29 rfl rfl) _ _ q14
                                  (@Tropic.Op.subRow q4 _ q2)))
                                have q39 := fun (q37 : Tropic.Good q4 true true q2) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q24) (@Iff.mp _ _ (@Tropic.Step.pow_odd q4 _ q2 2 rfl _) q37)
                                have q44 := fun (q42 : Tropic.Good q4 false false q2) => Tropic.Step.cmp_link _ q26 _ _ q25 (Tropic.Step.cmp_z _ _ _ _ q7) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q2 4 rfl) q42)
                                have q49 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 0)) 4) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 2)) 5) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))))
                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 29 3)))))))) 29 rfl rfl
                                have q51 := fun (q1 : ¬Input.M z ≤ q2) => have q34 := (fun (q32 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (Input.M z) q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q2)
                                  (@Tropic.Step.sign_cover q4 _ q32)) :); have q35 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (@Tropic.spot_intro q4 q11 5 _ 29 rfl rfl) (Classical.byContradiction q34) :); have q41 := (fun
                                  (q30 : ¬Tropic.Cmp q4 q26 q2 (Input.M z)) => have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q30) (Tropic.Pack.spot
                                  (Nat.pow 29 5)) q35 :); (Tropic.Lin.finish q4 q11 true q2 true (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.spot_intro q4 q11 3 q2 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 29 2))) (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q36) 0 (@Tropic.checked q4 q11 _ 29 rfl rfl) q39 :) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _
                                  (Tropic.spot_intro q4 q11 3 q2 29 rfl rfl) _ _ q14 (Classical.byContradiction q41) q44 (Tropic.Mag.twoMark q4 (Scale.v z.G)) :); have q46 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q11 _ _
                                  (@Tropic.Mag.weak q4 q11 _ q26 q5 _ (Tropic.spot_intro q4 q11 1 q5 29 rfl rfl) _ _ q14 q25 (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.twoMark q4 _)) 4) _ q45 :); have q47 := (Tropic.Mag.plus _ _ _ _
                                  (@Tropic.Mag.times q4 q11 _ _ (@Tropic.Mag.strong q4 q11 _ _ q6 _ (Tropic.spot_intro q4 q11 0 q6 29 rfl rfl) q5 _ (Tropic.spot_intro q4 q11 1 q5 29 rfl rfl) q7 q10) 3) _ q46 :);
                                  have q48 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q13 _ q29) _ q47 :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q6 29 rfl rfl) _ _
                                  (Tropic.spot_intro q4 q11 1 q5 29 rfl rfl) q7 q10 _ q48 q49 :); (Tropic.Mag.finish _ _ q50 :)
                                exact Classical.byContradiction q51)
  (suffices q0 : ∀ (F : Frame), ∀ {x7 : Ctx (Catalog.Sym (Catalog.tokens F.C))}, (@LE.le ℝ _ (Nat.cast (Nat.card x7.I)) (Nat.cast F.s.M)) → (@LE.le ℝ _ (Nat.cast F.s.M)
     (Nat.cast F.s.M ^ 5)) → Fintype.card x7.I ≤ F.s.M ∧ SlotList.size x7.toSlotList ≤ F.s.M ^ 5 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q9 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (idx c))
      have q23 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 5 (Input.M z)
      have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q40 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q38 := (fun
        (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run i))).C))) (q8 : Rep q6.stage c q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
        (fun i => q2 (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
        (contexts z) _ c _ q7 q10 q8 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (idx c) _ (fun i => (q7 i).I)
        (@Transfer.Prog.models_empty q6.stage) q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (idx c)) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (idx c)) _ (fun i => Nat.card
        (q7 i).I) (@Transfer.Prog.models_empty q6.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard (idx c))) _ (fun i => Nat.cast (Nat.card (q7 i).I)) (@Transfer.Prog.models_empty q6.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q15) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.M._proof_1 z) _ q10 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.M z) _ (fun i => Nat.cast (q2
        (q4.run (q6.run i))).s.M) q16 q17 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q18 :); have q37 := (fun (q20 : Reidx q6.stage) (q21 : ∀ (i : ShelfModel.Sample), LE.le (α := ℝ) (Nat.cast (Nat.card
        (SlotList.I (W := Catalog.Slot (g := (q2 (q4.run (q6.run (q20.run i)))).g) (Catalog.tokens (q2 (q4.run (q6.run (q20.run i)))).C)) (Ctx.toSlotList (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q20.run i)))).C)) (q7
        (q20.run i)))))) (Nat.cast (q2 (q4.run (q6.run (q20.run i)))).s.M)) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.M z) _ (fun i => Nat.cast (q2 (q4.run (q6.run (q20.run i)))).s.M)
        (@Transfer.Prog.models_empty q20.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Input.M._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q20.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx
        (Rep.reidx q3 q4) q6) q20))) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.M z ^ 5 :) _ ((fun i => Nat.cast (q2 (q4.run (q6.run
        (q20.run i)))).s.M ^ 5 : (ShelfModel.Sample → ℝ)) :) q22 q24 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q25 :); have q36 := (fun (q27 : Reidx q20.stage) (q28 : ∀ (i : ShelfModel.Sample), Nat.cast (q2
        (q4.run (q6.run (q20.run (q27.run i))))).s.M ≤ HPow.hPow (α := ℝ) (Nat.cast (q2 (q4.run (q6.run (q20.run (q27.run i))))).s.M) (OfNat.ofNat (nat_lit 5))) => have q29 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q6) q20) q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q20.run (q27.run i))))) (@Transfer.Prog.models_empty q27.stage) q29 :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ (fun i => q7 (q20.run (q27.run i))) q30 (Rep.reidx (@Rep.reidx _ _ _ c q7 q8 q20) q27) :);
        have q32 := (Transfer.Prog.tr_readProp _ ((fun ρ => Fintype.card ρ.2.I ≤ ρ.1.2.s.M ∧ SlotList.size ρ.2.toSlotList ≤ ρ.1.2.s.M ^ 5 : ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)) → Prop)) :) _ _ q31 :);
        have q34 := (fun (q33 : ShelfModel.Sample) => q0 _ (q21 (q27.run q33)) (q28 q33) :); (Transfer.doneBase q27.stage _ (Transfer.finish _ _ q32 q34) :) :); (Transfer.dischargeProof _ _ _ b _ q26 q36 :) :);
        (Transfer.dischargeProof _ _ _ a _ q19 q37 :) :); (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q38 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q42 :)
      exact Transfer.doneClose _ _ q44); clear c size h a b; intro F c a b)
  rw [Nat.card_eq_fintype_card] at a
  constructor
  · exact_mod_cast a
  · unfold SlotList.size; exact_mod_cast a.trans b

/-- Can ask for this context to have menu-local price laws. -/
theorem Stage.Sound.on (h : c.Sound) : On z (window c) := by
  unfold On
  (suffices q0 : ∀ (F : Frame) {c : Ctx (Catalog.Sym
     (Catalog.tokens F.C))}, (∀ (i : c.I), ∃ t, Inv.Palette.Good F.toPalette t ∧ c.slot i = Catalog.Slot.key t) → Fintype.card c.I ≤ F.s.M ∧ SlotList.size c.toSlotList ≤ F.s.M ^ 5 → ∃ t, Requested F.book t ∧ ∀ (w : Oracle.World), Inv.Palette.Holds F.extra
     (F.reader.table w) (F.reader.fee w) t → Window F c w from (by
      set_option backward.isDefEq.respectTransparency false in
      have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q52 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q50 := (fun
        (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run i))).C))) (q8 : Rep q6.stage c q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
        (fun i => q2 (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
        (contexts z) _ c _ q7 q9 q8 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : ρ.2.I), ∃ t, Inv.Palette.Good ρ.1.2.toPalette t ∧ ρ.2.slot i = Catalog.Slot.key t) _ _ q10 :); have q49 := (fun (q12 : Reidx q6.stage)
        (q13 : ∀ (i : ShelfModel.Sample) (i_1 : (q7 (q12.run i)).I), ∃ t, Inv.Palette.Good (q2 (q4.run (q6.run (q12.run i)))).toPalette t ∧ (q7 (q12.run i)).slot i_1 = Catalog.Slot.key t) => have q14 := (Transfer.Prog.tr_readProp _
        ((fun ρ => Fintype.card ρ.2.I ≤ ρ.1.2.s.M ∧ SlotList.size ρ.2.toSlotList ≤ ρ.1.2.s.M ^ 5 : ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)) → Prop)) :) _ _ (@Transfer.Prog.models_push _ _ _ _ _ c _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q4) q6) q12)) (@Rep.reidx _ _ _ c q7 q8 q12)) :); have q48 := (fun (q15 : Reidx q12.stage)
        (q16 : (∀ (i : ShelfModel.Sample), Fintype.card (q7 (q12.run (q15.run i))).I ≤ (q2 (q4.run (q6.run (q12.run (q15.run i))))).s.M ∧ SlotList.size (q7 (q12.run (q15.run i))).toSlotList ≤ (q2 (q4.run (q6.run (q12.run
        (q15.run i))))).s.M ^ 5 :)) => have q17 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q12) q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q12.run
        (q15.run i))))) (@Transfer.Prog.models_empty q15.stage) q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Inv.Palette.Ticket ρ.2.toPalette) _ _ q18 :); have q43 := (fun (q20 : Obj.El (Input.Tickets z))
        (q21 : Reidx q15.stage) (q22 : (i : ShelfModel.Sample) → Inv.Palette.Ticket (q2 (q4.run (q6.run (q12.run (q15.run (q21.run i)))))).toPalette) (q23 : Rep q21.stage q20 q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q12.run (q15.run (q21.run i)))))) (@Transfer.Prog.models_empty q21.stage) (@Rep.reidx _ _ _ z.f _ q17 q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        Inv.Palette.Ticket ρ.2.toPalette) (Input.Tickets z) _ q20 _ q22 q24 q23 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => Requested ρ.1.2.book ρ.2) _ _ q25 :); have q40 := (fun (q27 : Obj.El Oracle.Worlds)
        (q28 : Reidx q21.stage) (q29 : ShelfModel.Sample → Oracle.World) (q30 : Rep q28.stage q27 q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q12.run (q15.run
        (q21.run (q28.run i))))))) (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q17 q21) q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
        Oracle.World) Oracle.Worlds _ q27 _ q29 q31 q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Inv.Palette.Ticket ρ.1.2.toPalette) (Input.Tickets z) _ q20 _ (fun i => q22 (q28.run i)) q32
        (@Rep.reidx _ _ _ q20 q22 q23 q28) :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => Inv.Palette.Holds ρ.1.1.2.extra (ρ.1.1.2.reader.table ρ.1.2) (ρ.1.1.2.reader.fee ρ.1.2) ρ.2) _ _ q33 :); have q35 := (Rep.reidx
        (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q7 q8 q12) q15) q21) q28 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ (fun i => q7 (q12.run
        (q15.run (q21.run (q28.run i))))) q31 q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ q27 _ q29 q36 q30 :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Window ρ.1.1.2 ρ.1.2 ρ.2) _ _ q37 :); (Transfer.tr_arrow (Input.Done z q20 q27) (window c q27) _ _ q34 q38 :) :); have q41 := (Transfer.tr_all _ _ (fun w => Input.Done z q20 w → window c w) (fun i w => Inv.Palette.Holds (q2 (q4.run
        (q6.run (q12.run (q15.run (q21.run i)))))).extra ((q2 (q4.run (q6.run (q12.run (q15.run (q21.run i)))))).reader.table w) ((q2 (q4.run (q6.run (q12.run (q15.run (q21.run i)))))).reader.fee w) (q22 i) → Window (q2 (q4.run (q6.run
        (q12.run (q15.run (q21.run i)))))) (q7 (q12.run (q15.run (q21.run i)))) w) (@Transfer.tr_std q21.stage Type Oracle.World) q40 :); (Transfer.tr_and (Input.Needs z q20) _ _ _ q26 q41 :) :); have q44 := (Transfer.tr_ex
        (Input.Tickets z) _ (fun t => Input.Needs z t ∧ ∀ (w : Obj.El Oracle.Worlds), Input.Done z t w → window c w) (fun i t => Requested (q2 (q4.run (q6.run (q12.run (q15.run i))))).book t ∧ ∀ (w : Oracle.World), Inv.Palette.Holds (q2
        (q4.run (q6.run (q12.run (q15.run i))))).extra ((q2 (q4.run (q6.run (q12.run (q15.run i))))).reader.table w) ((q2 (q4.run (q6.run (q12.run (q15.run i))))).reader.fee w) t → Window (q2 (q4.run (q6.run (q12.run (q15.run i))))) (q7
        (q12.run (q15.run i))) w) q19 q43 :); have q46 := (fun (q45 : ShelfModel.Sample) => q0 _ (q13 (q15.run q45)) (q16 q45) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q44 q46) :) :); (Transfer.dischargeProof _ _ _
        (size h) _ q14 q48 :) :); (Transfer.dischargeProof _ _ _ (pure h) _ q11 q49 :) :); (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q50 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q52 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q54 :)
      exact Transfer.doneClose _ _ q56); clear c on h; intro F c p s)
  classical
  choose t g e using p
  let m : F.toPalette.Menu :=
    { keys := Finset.univ.image t
      card := Finset.card_image_le.trans (by simpa using s.1)
      good := fun x hx => by
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
        exact g i }
  have mem i : t i ∈ m.keys := Finset.mem_image_of_mem t (Finset.mem_univ i)
  refine ⟨.menu m,trivial,fun w hw => ⟨m,hw,⟨s.2,fun i => ?_⟩,fun i => ⟨_,mem i,e i⟩⟩⟩
  rw [e]
  exact .inl (mem i)
