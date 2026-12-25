-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Room
public import OAI.NumberTheory.EllipticRank.XTR.Grade.See

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

structure Tray (E : Lab C) where
  box : ∀ w, (E.V w).Sector
  legal : Legal box
  pos : 0 < ravg (fun w => (box w).obj.dim)


namespace Tray
variable (s : Tray E)

abbrev lab : Lab C where
  Ω := E.Ω
  V w := (s.box w).obj
  legal_V := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Sector.legal_obj J) (Plot.app (E.legal_V J) a)) (Plot.app (s.legal J) a)
  pos := s.pos

def lo : E.Cut := ⟨fun w => (s.box w).lo,by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Sector.legal_lo J) (Plot.app (E.legal_V J) a)) (Plot.app (s.legal J) a)⟩
def hi : E.Cut := ⟨fun w => (s.box w).hi,by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Sector.legal_hi J) (Plot.app (E.legal_V J) a)) (Plot.app (s.legal J) a)⟩

theorem lo_val (w) : s.lo w = (s.box w).lo := rfl
theorem hi_val (w) : s.hi w = (s.box w).hi := rfl

def up (a : s.lab.Cut) : E.Cut :=
  ⟨fun w => (s.box w).up (a w), by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Sector.legal_up J) (Plot.app (E.legal_V J) a_1)) (Plot.app (s.legal J) a_1)) (Plot.app (Plot.app (Cut.legal_val J)
    (legal_auto a J)) a_1)⟩
def down (x : E.Cut) : s.lab.Cut :=
  ⟨fun w => (s.box w).down (x w), by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Sector.legal_down J) (Plot.app (E.legal_V J) a)) (Plot.app (s.legal J) a)) (Plot.app (Plot.app (Cut.legal_val J)
    (legal_auto x J)) a)⟩
/-- Induced flag by taking `down` of each cut. -/
def see (X : E.Ray) : s.lab.Ray :=
  ⟨fun w => (s.box w).see (X w), by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sector.legal_see J) (Plot.app (E.legal_V J) a)) (Plot.app (s.legal J) a)) (Plot.app (Plot.app (Ray.legal_val J) (legal_auto X J)) a)⟩

theorem legal_up : Legal s.up := by unfold up; (set_option backward.isDefEq.respectTransparency false in
                                                         let q6 := internalSpace Dyn
                                                         have q45 := fun (q33 : Cut (lab s)) (q34 : Probe) => have q43 := (fun (q35 : Probe) (q36 : NSA.Obj.El (Arr q35.obj q34.obj)) (q37 : NSA.Obj.El q35.obj → NSA.Obj.El E.Ω)
                                                           (q38 : Plot q37) => have q39 := (Plot.app (@Sector.legal_up G κ C q35) (Plot.app (@legal_V G κ C E q35) q38) :); have q40 := (Plot.app q39 (Plot.app (@legal G κ C E s q35) q38) :);
                                                           have q41 := (@legal_auto _ _ _ (@Cut.instAllLegal G κ C (lab s)) q33 q35 :); have q42 := (Plot.app (Plot.app (@Cut.legal_val G κ C (lab s) q35) q41) q38 :); (Plot.app q40 q42 :) :);
                                                           (@plot_fun q34 (fun i => NSA.Obj.El E.Ω) (fun i x => Obj.Sub (E.V x)) q6 C.zoneSpace (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Sub.instLawZoneSpace) (fun i w => Sector.up
                                                              (s.box w) (q33.val w)) q43 :)
                                                         exact fun (q1 : Probe) => have q32 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Cut (lab s)) (q5 : Plot q4) => have q15 := (fun (q7 : Probe)
                                                           (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El E.Ω) (q10 : Plot q9) => have q11 := (Plot.app (@Sector.legal_up G κ C q7) (Plot.app
                                                           (@legal_V G κ C E q7) q10) :); have q12 := (Plot.app q11 (Plot.app (@legal G κ C E s q7) q10) :); have q13 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q7) (plot_id q7) :);
                                                           have q14 := (Plot.app (@Cut.legal_val G κ C (lab s) q7) (Plot.app (Plot.asLegal q5 q7) q13) :); (Plot.app q12 (Plot.app q14 q10) :) :); have q16 := (@plot_fun q2 (fun i =>
                                                           NSA.Obj.El E.Ω) (fun i x => Obj.Sub (E.V x)) q6 C.zoneSpace (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Sub.instLawZoneSpace) (fun i w => Sector.up (s.box w)
                                                           ((q4 i).val w)) q15 :); have q30 := (fun (q17 : NSA.Obj.El q2.obj) => fun (q18 : Probe) => have q27 := (fun (q19 : Probe) (q20 : NSA.Obj.El (Arr q19.obj q18.obj))
                                                           (q21 : NSA.Obj.El q19.obj → NSA.Obj.El E.Ω) (q22 : Plot q21) => have q23 := (Plot.app (@Sector.legal_up G κ C q19) (Plot.app (@legal_V G κ C E q19) q22) :);
                                                           have q24 := (Plot.app q23 (Plot.app (@legal G κ C E s q19) q22) :); have q25 := (@legal_auto _ _ _ (@Cut.instAllLegal G κ C (lab s)) (q4 q17) q19 :); have q26 := (Plot.app (Plot.app
                                                           (@Cut.legal_val G κ C (lab s) q19) q25) q22 :); (Plot.app q24 q26 :) :); (@plot_fun q18 (fun i => NSA.Obj.El E.Ω) (fun i x => Obj.Sub (E.V x)) q6 C.zoneSpace (fun i =>
                                                           instLawElInternalSpaceDyn E.Ω) (fun i x => Sub.instLawZoneSpace) (fun i w => Sector.up (s.box w) ((q4 q17).val w)) q27 :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                           (@Cut.legal_mk G κ C E q2) q16) q30 (@plot_proof q2 _ q30) :) :); (@plot_fun q1 (fun i => Cut (lab s)) (fun i x => Cut E) (Space.hom q6 C.zoneSpace) (Space.hom q6 C.zoneSpace)
                                                                                                                                (fun i => Cut.instLawHomInternalSpaceDynZoneSpace) (fun i x => Cut.instLawHomInternalSpaceDynZoneSpace)
                                                                                                                                (fun i a => { val := fun w => Sector.up (s.box w) (a.val w), legal := q45 a }) q32 :))
theorem legal_down : Legal s.down := by unfold down; (set_option backward.isDefEq.respectTransparency false in
                                                               let q6 := internalSpace Dyn
                                                               let q10 := (lab s).Ω
                                                               let q17 := fun x => Obj.Sub (Sector.obj (s.box x))
                                                               have q47 := fun (q35 : Cut E) (q36 : Probe) => have q45 := (fun (q37 : Probe) (q38 : NSA.Obj.El (Arr q37.obj q36.obj)) (q39 : NSA.Obj.El q37.obj → NSA.Obj.El q10)
                                                                 (q40 : Plot q39) => have q41 := (Plot.app (@Sector.legal_down G κ C q37) (Plot.app (@legal_V G κ C E q37) q40) :); have q42 := (Plot.app q41 (Plot.app
                                                                 (@legal G κ C E s q37) q40) :); have q43 := (@legal_auto _ _ _ (@Cut.instAllLegal G κ C E) q35 q37 :); have q44 := (Plot.app (Plot.app
                                                                 (@Cut.legal_val G κ C E q37) q43) q40 :); (Plot.app q42 q44 :) :);
                                                                 (@plot_fun q36 (fun i => NSA.Obj.El q10) (fun i => q17) q6 C.zoneSpace (fun i => instLawElInternalSpaceDyn q10) (fun i x => Sub.instLawZoneSpace) (fun i w => Sector.down
                                                                    (s.box w) (q35.val w)) q45 :)
                                                               exact fun (q1 : Probe) => have q34 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Cut E) (q5 : Plot q4) => have q16 := (fun (q7 : Probe)
                                                                 (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El q10) (q11 : Plot q9) => have q12 := (Plot.app (@Sector.legal_down G κ C q7) (Plot.app
                                                                 (@legal_V G κ C E q7) q11) :); have q13 := (Plot.app q12 (Plot.app (@legal G κ C E s q7) q11) :); have q14 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q7)
                                                                 (plot_id q7) :); have q15 := (Plot.app (@Cut.legal_val G κ C E q7) (Plot.app (Plot.asLegal q5 q7) q14) :); (Plot.app q13 (Plot.app q15 q11) :) :); have q18 := (@plot_fun q2
                                                                 (fun i => NSA.Obj.El q10) (fun i => q17) q6 C.zoneSpace (fun i => instLawElInternalSpaceDyn q10) (fun i x => Sub.instLawZoneSpace) (fun i w => Sector.down (s.box w)
                                                                 ((q4 i).val w)) q16 :); have q32 := (fun (q19 : NSA.Obj.El q2.obj) => fun (q20 : Probe) => have q29 := (fun (q21 : Probe) (q22 : NSA.Obj.El (Arr q21.obj q20.obj))
                                                                 (q23 : NSA.Obj.El q21.obj → NSA.Obj.El q10) (q24 : Plot q23) => have q25 := (Plot.app (@Sector.legal_down G κ C q21) (Plot.app (@legal_V G κ C E q21) q24) :);
                                                                 have q26 := (Plot.app q25 (Plot.app (@legal G κ C E s q21) q24) :); have q27 := (@legal_auto _ _ _ (@Cut.instAllLegal G κ C E) (q4 q19) q21 :); have q28 := (Plot.app (Plot.app
                                                                 (@Cut.legal_val G κ C E q21) q27) q24 :); (Plot.app q26 q28 :) :); (@plot_fun q20 (fun i => NSA.Obj.El q10) (fun i => q17) q6 C.zoneSpace (fun i =>
                                                                 instLawElInternalSpaceDyn q10) (fun i x => Sub.instLawZoneSpace) (fun i w => Sector.down (s.box w) ((q4 q19).val w)) q29 :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                                 (@Cut.legal_mk G κ C (lab s) q2) q18) q32 (@plot_proof q2 _ q32) :) :);
                                                                 (@plot_fun q1 (fun i => Cut E) (fun i x => Cut (lab s)) (Space.hom q6 C.zoneSpace) (Space.hom q6 C.zoneSpace) (fun i => Cut.instLawHomInternalSpaceDynZoneSpace) (fun i x =>
                                                                    Cut.instLawHomInternalSpaceDynZoneSpace) (fun i x => { val := fun w => Sector.down (s.box w) (x.val w), legal := q47 x }) q34 :))
theorem legal_see : Legal s.see := by unfold see; (set_option backward.isDefEq.respectTransparency false in
                                                            let q6 := internalSpace Dyn
                                                            let q10 := (lab s).Ω
                                                            let q17 := fun x => Obj.Flag (Sector.obj (s.box x))
                                                            have q47 := fun (q35 : Ray E) (q36 : Probe) => have q45 := (fun (q37 : Probe) (q38 : NSA.Obj.El (Arr q37.obj q36.obj)) (q39 : NSA.Obj.El q37.obj → NSA.Obj.El q10)
                                                              (q40 : Plot q39) => have q41 := (Plot.app (@Sector.legal_see G κ C q37) (Plot.app (@legal_V G κ C E q37) q40) :); have q42 := (Plot.app q41 (Plot.app
                                                              (@legal G κ C E s q37) q40) :); have q43 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) q35 q37 :); have q44 := (Plot.app (Plot.app (@Ray.legal_val G κ C E q37) q43) q40 :);
                                                              (Plot.app q42 q44 :) :); (@plot_fun q36 (fun i => NSA.Obj.El q10) (fun i => q17) q6 (Flag.space C) (fun i => instLawElInternalSpaceDyn q10) (fun i x => Flag.instLawSpace)
                                                                                          (fun i w => Sector.see (s.box w) (q35.val w)) q45 :)
                                                            exact fun (q1 : Probe) => have q34 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Ray E) (q5 : Plot q4) => have q16 := (fun (q7 : Probe)
                                                              (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El q10) (q11 : Plot q9) => have q12 := (Plot.app (@Sector.legal_see G κ C q7) (Plot.app
                                                              (@legal_V G κ C E q7) q11) :); have q13 := (Plot.app q12 (Plot.app (@legal G κ C E s q7) q11) :); have q14 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q7) (plot_id q7) :);
                                                              have q15 := (Plot.app (@Ray.legal_val G κ C E q7) (Plot.app (Plot.asLegal q5 q7) q14) :); (Plot.app q13 (Plot.app q15 q11) :) :); have q18 := (@plot_fun q2 (fun i =>
                                                              NSA.Obj.El q10) (fun i => q17) q6 (Flag.space C) (fun i => instLawElInternalSpaceDyn q10) (fun i x => Flag.instLawSpace) (fun i w => Sector.see (s.box w) ((q4 i).val w)) q16 :);
                                                              have q32 := (fun (q19 : NSA.Obj.El q2.obj) => fun (q20 : Probe) => have q29 := (fun (q21 : Probe) (q22 : NSA.Obj.El (Arr q21.obj q20.obj))
                                                              (q23 : NSA.Obj.El q21.obj → NSA.Obj.El q10) (q24 : Plot q23) => have q25 := (Plot.app (@Sector.legal_see G κ C q21) (Plot.app (@legal_V G κ C E q21) q24) :);
                                                              have q26 := (Plot.app q25 (Plot.app (@legal G κ C E s q21) q24) :); have q27 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) (q4 q19) q21 :); have q28 := (Plot.app (Plot.app
                                                              (@Ray.legal_val G κ C E q21) q27) q24 :); (Plot.app q26 q28 :) :); (@plot_fun q20 (fun i => NSA.Obj.El q10) (fun i => q17) q6 (Flag.space C) (fun i =>
                                                              instLawElInternalSpaceDyn q10) (fun i x => Flag.instLawSpace) (fun i w => Sector.see (s.box w) ((q4 q19).val w)) q29 :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                              (@Ray.legal_mk G κ C (lab s) q2) q18) q32 (@plot_proof q2 _ q32) :) :);
                                                              (@plot_fun q1 (fun i => Ray E) (fun i x => Ray (lab s)) (Space.hom q6 (Flag.space C)) (Space.hom q6 (Flag.space C)) (fun i => Ray.instLawHomInternalSpaceDynSpace) (fun i x =>
                                                                 Ray.instLawHomInternalSpaceDynSpace) (fun i X => { val := fun w => Sector.see (s.box w) (X.val w), legal := q47 X }) q34 :))
theorem up_val (a w) : s.up a w = (s.box w).up (a w) := rfl
theorem down_val (a w) : s.down a w = (s.box w).down (a w) := rfl
theorem see_val (X w) : s.see X w = (s.box w).see (X w) := rfl

@[simp] theorem up_bot : s.up ⊥ = s.lo := rfl
@[simp] theorem up_top : s.up ⊤ = s.hi := rfl
@[simp] theorem up_inf (a b) : s.up (a ⊓ b) = s.up a ⊓ s.up b := rfl
@[simp] theorem up_sup (a b) : s.up (a ⊔ b) = s.up a ⊔ s.up b := rfl

theorem up_down (a) : s.up (s.down a) = a ⊓ s.hi ⊔ s.lo := rfl
theorem up_down' (a) : s.up (s.down a) = (a ⊔ s.lo) ⊓ s.hi := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Sector.up (s.box w) (Sector.down (s.box w) (a.val w)) = (a.val w ⊔ (s.box w).lo) ⊓ (s.box w).hi from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @id (∀ (w : NSA.Obj.El E.Ω), (up s (down s a)).val w = ((a ⊔ lo s) ⊓ hi s).val w) q0
      exact Cut.pilot_eq _ _ q1)); exact fun _ => Sector.up_down' ..

@[simp] theorem down_top : s.down ⊤ = ⊤ := by (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Sector.down (s.box w) ⊤ = ⊤ from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  have q1 := @id (∀ (w : NSA.Obj.El (lab s).Ω), (down s ⊤).val w = Cut.val ⊤ w) q0
                                                  exact Cut.pilot_eq _ _ q1)); intro; exact Sector.down_top _
@[simp] theorem down_bot : s.down ⊥ = ⊥ := by (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Sector.down (s.box w) ⊥ = ⊥ from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  have q1 := @id (∀ (w : NSA.Obj.El (lab s).Ω), (down s ⊥).val w = Cut.val ⊥ w) q0
                                                  exact Cut.pilot_eq _ _ q1)); intro; exact Sector.down_bot _

@[simp] theorem see_cut (X t) : (s.see X).cut t = s.down (X.cut t) := rfl

/-- Fraction of total mass. -/
def share := s.lab.mass / E.mass

theorem rebase (f) : s.share * s.lab.mean f = E.mean f := by
  unfold share mean
  field_simp [s.lab.mass_pos.ne']

theorem share_eq : s.share = s.hi.dim - s.lo.dim := by
  change E.stat (fun w => (s.box w).obj.dim) (by exact fun I => plot_fun fun J r x a => Plot.app (legal_dim J) (Plot.app (Plot.app (Sector.legal_obj J) (Plot.app (E.legal_V J) a)) (Plot.app (s.legal J) a))) = _
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), dim (Sector.obj (s.box w)) = Sub.dim (s.box w).hi - Sub.dim (s.box w).lo from (by
      set_option backward.isDefEq.respectTransparency false in
      have q10 := fun (q1 : Probe) => have q8 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El E.Ω) (q5 : Plot q4) => have q6 := (Plot.app (@Sector.legal_obj G κ C q2) (Plot.app
        (@legal_V G κ C E q2) q5) :); (Plot.app (@legal_dim G κ C q2) (Plot.app q6 (Plot.app (@legal G κ C E s q2) q5)) :) :);
        (@plot_fun q1 (fun i => NSA.Obj.El E.Ω) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i w => dim
           (Sector.obj (s.box w))) q8 :)
      have q11 := Stat.sub (@Cut.stat_dim G κ C E (hi s)) (@Cut.stat_dim G κ C E (lo s))
      have q12 := @id (∀ (w : NSA.Obj.El E.Ω), dim (Sector.obj (s.box w)) = Sub.dim ((hi s).val w) - Sub.dim ((lo s).val w)) q0
      exact Stat.same (eval_stat q10) q11 q12)); intro; exact Sector.dim_obj _

theorem share_pos : 0 < s.share :=
  div_pos s.lab.mass_pos E.mass_pos

theorem small : s.share ≤ 1 := by (set_option backward.isDefEq.respectTransparency false in
                                   have q2 := @Scale.instIsStrictOrderedRingR G
                                   let q3 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 }
                                   let q4 := Tropic.Step.one q3
                                   let q5 := Tropic.Op.sub q3 (share s) q4
                                   let q6 := Cut.dim (hi s)
                                   let q7 := Tropic.Op.sub q3 q6 q4
                                   let q8 : (Tropic.Basis q3) := { base := 17, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q4) (Tropic.fork q3 2 (fun h => share s) fun h => q6 - Cut.dim (lo s)))
                                                                     (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => Cut.dim (lo s)) fun h => q6) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 (share s) (q6 - Cut.dim (lo s))) fun h => q7)) }
                                   have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 0 q5 17 rfl rfl) _ _ (Tropic.spot_intro q3 q8 1 q4 17 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 (share s) 17 rfl rfl) (Tropic.Op.subRow q3
                                     (share s) q4)
                                   have q10 := Tropic.spot_intro q3 q8 3 (q6 - Cut.dim (lo s)) 17 rfl rfl
                                   have q11 := Tropic.spot_intro q3 q8 4 (Cut.dim (lo s)) 17 rfl rfl
                                   have q12 := Tropic.Lin.radd q3 q8 (q6 - Cut.dim (lo s)) (Tropic.Pack.spot (Nat.pow 17 3)) q10 (Cut.dim (lo s)) (Tropic.Pack.spot (Nat.pow 17 4)) q11 q6 (Tropic.Pack.spot (Nat.pow 17 5))
                                     (Tropic.spot_intro q3 q8 5 q6 17 rfl rfl) (Tropic.Op.subRow q3 q6 (Cut.dim (lo s)))
                                   have q13 := Tropic.Lin.rzNeg q3 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) q12
                                   have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q13
                                   have q15 := Tropic.Lin.rzPlus _ _ _ q14 _ (@Tropic.Lin.rzPlus q3 q8 _ (@Tropic.Lin.radd q3 q8 _ _ (@Tropic.spot_intro q3 q8 6 _ 17 rfl rfl) _ _ q10 _ _ (Tropic.spot_intro q3 q8 2 (share s) 17 rfl rfl)
                                     (@Tropic.Op.subRow q3 _ _)) _ (@Tropic.Lin.radd q3 q8 q7 _ (@Tropic.spot_intro q3 q8 7 q7 17 rfl rfl) q4 _ (Tropic.spot_intro q3 q8 1 q4 17 rfl rfl) q6 _ (Tropic.spot_intro q3 q8 5 q6 17 rfl rfl)
                                     (@Tropic.Op.subRow q3 q6 q4)))
                                   have q16 := Tropic.Lin.ofGood _ _ true q5 false _ _ q11 (@Cut.dim_nonneg G κ C E (lo s))
                                   have q17 := Tropic.Lin.plus q3 q8 true q5 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1)))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 17 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))))
                                     (Tropic.Lin.ofZero _ _ true q5 _ q15) (Tropic.Pack.spot (Nat.pow 17 4)) q16
                                   have q18 := Tropic.spot_intro q3 q8 6 (Tropic.Op.sub q3 (share s) (q6 - Cut.dim (lo s))) 17 rfl rfl
                                   have q19 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ _) (@share_eq G κ C E s))
                                   have q20 := @Iff.mp (q6 ≤ 1) (Tropic.Good q3 true true q7) (Tropic.Op.leSub q3 q6 q4) (@Cut.unit G κ C E (hi s))
                                   have q21 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q3 q8 7 q7 17 rfl rfl) q20
                                   have q22 := Tropic.Lin.plus q3 q8 true q5 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q18 q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q21
                                   have q26 := fun (q1 : ¬share s ≤ 1) => have q24 := (fun (q23 : Tropic.Good q3 true true q5) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ q4) q23) :);
                                     (Tropic.Lin.finish q3 q8 true q5 true (Tropic.Pack.spot (Nat.pow 17 0)) (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7))
                                        (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q22) 0 (@Tropic.checked q3 q8 _ 17 rfl rfl) q24 :)
                                   exact Classical.byContradiction q26)

theorem leak_up (a b) : (s.up a).leak (s.up b) = s.share * a.leak b := by
  unfold Cut.leak
  rw [rebase]
  congr 1; funext; exact Sector.leak_up ..

theorem dim_down (a) : s.share * (s.down a).dim ≤ a.dim := by
  unfold Cut.dim; rw [rebase]
  exact (stat_mean (l := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Sub.legal_dim J) (Plot.app ((lab s).legal_V J) a_1)) (Plot.app (Plot.app (Cut.legal_val J) (legal_auto (down s a) J)) a_1)) E _).le (stat_mean
    (l := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Sub.legal_dim J) (Plot.app (E.legal_V J) a_1)) (Plot.app (Plot.app (Cut.legal_val J) (legal_auto a J)) a_1)) E _) (fun w => by
    dsimp only [_root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.pull_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bit_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.cut_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Tray.lo_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.scale_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Tray.see_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.zero_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.const_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.top_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Tray.hi_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bot_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Tray.up_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.add_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Tray.down_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.pull_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.bend_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.shift_val];
      rw [Sector.dim_down]
    exact (sub_le_self _ (Sub.dim_nonneg _)).trans (Sub.dim_mono inf_le_left))

theorem zbox {r} {X : E.Ray} (h : X.ZBox r) : (s.see X).ZBox r := by
  intro w
  rw [see_val]
  refine ⟨fun t => ?_,⟨fun l => ?_,fun l => ?_⟩⟩
  · rw [Sector.cut_see,Sector.cut_see,(h w).integral t]
  · rw [Sector.cut_see,(h w).within.low l,Sector.down_top]
  · rw [Sector.cut_see,(h w).within.high l,Sector.down_bot]

theorem whole {p} {X : E.Ray} : X.Whole p → (s.see X).Whole p :=
  fun ⟨r,n,m,x⟩ => ⟨r,n,m,s.zbox x⟩

variable {p : G.R}

def Wide (p : G.R) := s.share⁻¹ ≼ₐ[p] 1

variable {s} (h : s.Wide p)
include h

theorem Wide.up_wall {a b} : wall p (s.up a) ≤ wall p (s.up b) ↔
    wall p a ≤ wall p b := by
  rw [wall_le,wall_le]; constructor <;> intro <;> (first
                                                   | (set_option backward.isDefEq.respectTransparency false in
                                                      rename_i qi1
                                                      have q3 := @Scale.instIsStrictOrderedRingR G
                                                      let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                                                      let q5 := share s
                                                      let q6 := q5 * Cut.leak a b
                                                      let q7 := Cut.leak (up s a) (up s b)
                                                      let q8 := Tropic.Step.one q4
                                                      let q9 := q5⁻¹
                                                      let q10 := Tropic.Op.sub q4 q7 q6
                                                      let q11 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q8) fun h => Cut.leak a b)) (Tropic.fork q4 4
                                                        (Tropic.fork q4 3 (fun h => q5) fun h => q6) (Tropic.fork q4 5 (fun h => q9) fun h => q10)) }
                                                      have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 6 q10 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 4 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q7 15 rfl rfl)
                                                        (Tropic.Op.subRow q4 q7 q6)
                                                      have q13 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                                      have q15 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q7 q6) (@leak_up G κ C E s a b))
                                                      have q16 := Tropic.Lin.ofGood q4 q11 true q6 false q10 (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q4 q11 6 q10 15 rfl rfl) q15
                                                      have q23 := fun (q19 : Tropic.Good q4 false false q5) => have q20 := (Iff.mpr (Tropic.Step.inv_good q4 q5 q9 rfl false false) q19 :); have q21 := (Iff.mp
                                                        (Tropic.Step.inv_good q4 q5 q9 rfl true true) (Tropic.Step.of_zero q4 q9 true q20) :);
                                                        (@Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@share_pos G κ C E s) q21 :)
                                                      have q26 := @Iff.mp _ (¬Tropic.Cmp q4 p q8 q7) (@Iff.refl _) qi1
                                                      have q30 := fun (q28 : ¬Tropic.Good q4 true false q9) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@share_pos G κ C E s) (@Iff.mp _ _
                                                        (Tropic.Step.inv_good q4 q5 q9 rfl true true) (@Tropic.Step.sign_cover q4 q9 q28))
                                                      have q31 := Iff.mp (Tropic.Step.inv_good q4 q5 q9 rfl true false) (Classical.byContradiction q30)
                                                      have q32 := Tropic.Step.prod_sign q4 q5 (Cut.leak a b) q6 rfl false false q31 (@Cut.nonneg G κ C (lab s) a b)
                                                      have q39 := Tropic.Mag.ofOne q4 q11 (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q4 q11 1 q8 15 rfl rfl)
                                                      have q40 := Tropic.Mag.negUnit q4 q11 (Tropic.Pack.spot (Nat.pow 15 1)) q39
                                                      have q41 := Tropic.Mag.ofUnit q4 q11 p (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q40
                                                      have q42 := Tropic.spot_intro q4 q11 2 (Cut.leak a b) 15 rfl rfl
                                                      have q46 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q11 3 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 5 q9 15 rfl rfl) rfl q23
                                                      have q49 := fun (q47 : Tropic.Good q4 false false q9) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@share_pos G κ C E s) (@Iff.mp _ _
                                                        (Tropic.Step.inv_good q4 q5 q9 rfl true true) (@Tropic.Step.of_zero q4 q9 _ q47))
                                                      have q50 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 5 q9 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q8 15 rfl rfl) h q49 (Tropic.Mag.rootMark q4 p)
                                                      have q52 := Tropic.Mag.ofUnit _ _ p _ q46
                                                      have q55 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 15 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 15 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                        (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 15 4)))))))) 15 rfl rfl
                                                      have q57 := fun (q1 : ¬Cut.Below p a b) => have q25 := (fun (q24 : ¬Tropic.Cmp q4 p q8 (Cut.leak a b)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q24) :);
                                                        have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) (Tropic.Step.cmp_z _ _ _ _ q26) :); have q34 := (fun (q18 : Tropic.Good q4 true true q6) =>
                                                        Tropic.Step.prod_nz q4 q5 (Cut.leak a b) q6 rfl q23 q27 (Tropic.Step.sign_zero _ _ q32 q18) :); have q36 := (fun (q2 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q6 q7) =>
                                                        have q14 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q11 0 q7 15 rfl rfl) q2 :); have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 15 0))) q14 (Tropic.Pack.spot (Nat.pow 15 6)) q16 :); (Tropic.Lin.finish q4 q11 true q6 true (Tropic.Pack.spot (Nat.pow 15 4)) (@Tropic.spot_intro q4 _ 4 q6 15 rfl rfl)
                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 15 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q17) 0
                                                        (@Tropic.checked q4 q11 _ 15 rfl rfl) q34 :) :); have q37 := (Tropic.Step.prod_nz q4 q5 (Cut.leak a b) q6 rfl q23 q27 :); have q38 := (Tropic.Step.cmp_link _ _ _ _
                                                        (Classical.byContradiction q36) q37 :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q8 15 rfl rfl) _ _ q42 (Classical.byContradiction q25)
                                                        (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.rootMark q4 p) :); have q44 := (Tropic.Mag.ofUnit _ _ p _ (@Tropic.Mag.negUnit q4 q11 _ (@Tropic.Mag.ofMul q4 q11 q5 _
                                                        (@Tropic.spot_intro q4 q11 3 q5 15 rfl rfl) _ _ q42 q6 _ (Tropic.spot_intro q4 q11 4 q6 15 rfl rfl) rfl q37)) :); have q45 := (Tropic.Mag.plus _ _ _ _ q41 _
                                                        (Tropic.Mag.plus _ _ _ _ q43 _ q44) :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 4 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q7 15 rfl rfl)
                                                        (Classical.byContradiction q36) q37 (Tropic.Mag.twoMark q4 p) :); have q53 := (Tropic.Mag.plus _ _ _ _ q50 _ q51 :); have q54 := (Tropic.Mag.plus _ _ _ _ q45 _
                                                        (Tropic.Mag.plus _ _ _ _ q52 _ q53) :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q7 15 rfl rfl) _ _
                                                        (Tropic.spot_intro q4 q11 1 q8 15 rfl rfl) q26 q38 _ q54 q55 :); (Tropic.Mag.finish _ _ q56 :)
                                                      exact Classical.byContradiction q57)
                                                   | (set_option backward.isDefEq.respectTransparency false in
                                                      rename_i qi1
                                                      have q3 := @Scale.instIsStrictOrderedRingR G
                                                      let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                                                      let q6 := Tropic.Step.two q4
                                                      let q7 := Cut.leak (up s a) (up s b)
                                                      let q8 := share s
                                                      let q9 := q8 * Cut.leak a b
                                                      let q10 := Tropic.Step.one q4
                                                      let q11 := Tropic.Op.sub q4 q7 q9
                                                      let q12 := Tropic.Op.sub q4 q8 q10
                                                      let q13 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Cut.leak a b) (Tropic.fork q4 1 (fun h => q10) fun h => q7)) (Tropic.fork q4 4
                                                        (Tropic.fork q4 3 (fun h => q8) fun h => q9) (Tropic.fork q4 5 (fun h => q11) fun h => q12)) }
                                                      have q14 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q7 q9) (@leak_up G κ C E s a b))
                                                      have q15 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q13 5 q11 13 rfl rfl) q14
                                                      have q22 := @Iff.mp _ (¬Tropic.Cmp q4 p q10 (Cut.leak a b)) (Iff.refl (¬Grow p 1 (Cut.leak a b))) qi1
                                                      have q32 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q13 1 q10 13 rfl rfl)
                                                      have q33 := Tropic.Mag.ofUnit _ _ p _ (Tropic.Mag.negUnit _ _ _ q32)
                                                      have q38 := @Iff.mp (q8 ≤ 1) (Tropic.Good q4 true true q12) (Tropic.Op.leSub q4 q8 q10) (@small G κ C E s)
                                                      have q39 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q13 6 q12 13 rfl rfl) q38
                                                      have q43 := fun (q36 : ¬Tropic.Cmp q4 q6 q8 q10) => have q37 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q13 1 q10 13 rfl rfl) q36 :);
                                                        have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q39 :);
                                                        have q41 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q13 _ q8 _ (@Tropic.Lin.radd q4 q13 q12 _ (@Tropic.spot_intro q4 q13 6 q12 13 rfl rfl) q10 _
                                                        (Tropic.spot_intro q4 q13 1 q10 13 rfl rfl) q8 _ (Tropic.spot_intro q4 q13 3 q8 13 rfl rfl) (@Tropic.Op.subRow q4 q8 q10))) _ q40 :);
                                                        (Tropic.Lin.finish q4 q13 true q8 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q4 q13 3 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) q41 0 (@Tropic.checked q4 q13 _ 13 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q8)
                                                        (@share_pos G κ C E s)) :)
                                                      have q45 := Tropic.Step.inv_good q4 q8 (q8⁻¹) rfl false false
                                                      have q49 := fun (q44 : Tropic.Good q4 false false q8) => have q46 := (Tropic.Step.of_zero q4 (q8⁻¹) true (Iff.mpr q45 q44) :); have q47 := (Iff.mp (Tropic.Step.inv_good q4 q8
                                                        (q8⁻¹) rfl true true) q46 :); (@Iff.mp (0 < q8) (¬Tropic.Good q4 true true q8) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q8) (@share_pos G κ C E s) q47 :)
                                                      have q50 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 3 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q10 13 rfl rfl) (Classical.byContradiction q43) q49
                                                        (Tropic.Mag.twoMark q4 p)
                                                      have q53 := Tropic.spot_intro q4 q13 0 (Cut.leak a b) 13 rfl rfl
                                                      have q54 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                                                      have q56 := fun (q1 : ¬Cut.Below p (up s a) (up s b)) => have q21 := (fun (q20 : ¬Tropic.Cmp q4 p q10 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :); have q25 := (fun
                                                        (q19 : Tropic.Good q4 true true q7) => have q23 := (Tropic.Step.sign_zero q4 q7 (@Cut.nonneg G κ C E (up s a) (up s b)) q19 :); (Tropic.Step.cmp_link _ _ _ _
                                                        (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q22) q23 :) :); have q27 := (fun (q5 : ¬Tropic.Cmp q4 q6 q7 q9) => have q16 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                        (Tropic.spot_intro q4 q13 4 q9 13 rfl rfl) q5 :); have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q16 (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 13 5))) q15 :); have q18 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q7 _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 13 rfl rfl) q9 _
                                                        (@Tropic.spot_intro q4 _ 4 q9 13 rfl rfl) q7 _ (@Tropic.spot_intro q4 _ 2 q7 13 rfl rfl) (@Tropic.Op.subRow q4 q7 q9))) _ q17 :); (Tropic.Lin.finish q4 q13 true q7 true
                                                        (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q4 _ 2 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot
                                                        (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 13 5))))) q18 0 (@Tropic.checked q4 q13 _ 13 rfl rfl) q25 :) :); have q28 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q22) :);
                                                        have q31 := (fun (q2 : Tropic.Good q4 false false (Cut.leak a b)) => have q29 := (Tropic.Step.prod_right q4 q8 (Cut.leak a b) q9 rfl q2 :); (Tropic.Step.cmp_link _ _ _ _
                                                        (Classical.byContradiction q27) q28 q29 :) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 q7 13 rfl rfl)
                                                        (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q22) (Tropic.Mag.rootMark q4 p) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 2 q7 13 rfl rfl) _ _
                                                        (Tropic.spot_intro q4 q13 4 q9 13 rfl rfl) (Classical.byContradiction q27) q28 (Tropic.Mag.twoMark q4 p) :); have q51 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q13 p _
                                                        (@Tropic.Mag.ofMul q4 q13 q8 _ (@Tropic.spot_intro q4 q13 3 q8 13 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 0 _ 13 rfl rfl) q9 _ (Tropic.spot_intro q4 q13 4 q9 13 rfl rfl) rfl
                                                        (@Tropic.Step.cmp_link q4 q6 q7 q9 (Classical.byContradiction q27) q28))) _ (Tropic.Mag.plus _ _ _ _ q35 _ q50) :); have q52 := (Tropic.Mag.plus _ _ _ _
                                                        (Tropic.Mag.plus _ _ _ _ q33 _ q34) _ q51 :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ q53 _ _ (Tropic.spot_intro q4 q13 1 q10 13 rfl rfl) q22 q31 _ q52 q54 :);
                                                        (Tropic.Mag.finish _ _ q55 :)
                                                      exact Classical.byContradiction q56))

theorem Wide.up_eq {a b} : wall p (s.up a) = wall p (s.up b) ↔
    wall p a = wall p b := by rw [le_antisymm_iff,h.up_wall,h.up_wall,← le_antisymm_iff]

end Tray
end OAI.NumberTheory.RankCircuits.XTR.Lab
