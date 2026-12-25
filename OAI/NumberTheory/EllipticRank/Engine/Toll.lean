-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.Card
public import OAI.NumberTheory.EllipticRank.Engine.EntailLinear

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}
variable {o : Obs G}

namespace Market

variable (M)

/-- Conditional price of sensing the output; will give length. -/
def width (r : Sensor a) (E : Card B a) :=
  M.cost (E.full r) - M.cost E.g

def cross (r : Sensor a) (E F : Card B a) :=
  M.cost (E.g ⊔ F.lock r E.x)

/-- Fee for testing card E against F: net increment from applying F on
a fresh socket with a lock. -/
def toll (r : Sensor a) (E F : Card B a) :=
  M.cross r (E.into (L s)) (F.into (R s)) - M.cost E.g - M.cost (F.full r)

variable {r : Sensor a}

theorem full_into (hr : B.sense r) (E : Card B a) (i) :
    M.cost ((E.into i).full r) = M.cost (E.full r) := by
  rw [← Card.plug_full,M.inPlug (E.ok_full hr)]

theorem cross_into (hr : B.sense r) (E F : Card B a) (i) :
    M.cross r (E.into i) (F.into i) = M.cross r E F := by
  unfold cross
  rw [← M.inPlug (E.ok.sup (F.ok_lock hr E.good)) i,Op.load_sup,F.plug_lock]
  rfl

theorem toll_pair (hr : B.sense r) (E F : Card B a) {f i : Socket s} (a : f.Apart i) :
    M.toll r E F = M.cross r (E.into f) (F.into i) - M.cost E.g - M.cost (F.full r) := by
  obtain ⟨k,rfl,rfl⟩ := from_pair a
  rw [← Card.into_into,← Card.into_into,M.cross_into hr]; rfl

/-- Compute with `E` in place and `F` on a fresh socket. -/
theorem toll_at (hr : B.sense r) (E F : Card B a) {i : Socket s} (u : E.On i.rangeᶜ) :
    M.toll r E F = M.delta E.g ((F.into i).lock r E.x) - M.cost (F.full r) := by
  obtain ⟨k,rk,lk⟩ := socket_split i
  unfold toll
  rw [← u.congr lk,← rk,← Card.into_into,M.cross_into hr]
  rfl

theorem toll_nonneg (hr : B.sense r) (E F : Card B a) : 0 ≤ M.toll r E F := by
  obtain ⟨f,i,a⟩ : ∃ f i : Socket s, f.Apart i := ⟨_,_,LR⟩
  rw [M.toll_pair hr _ _ a]
  have out := (E.on_into f).mono a
  have h := M.triangle (E.into f).ok ((F.into i).ok_lock hr (E.into f).good) out.1
  rw [(F.on_into i).cut_lock r out.2,M.full_into hr,
    show M.cost (E.into f).g = _ from M.inPlug E.ok f] at h
  unfold cross; linarith

theorem cross_comm (hr : B.sense r) (E F : Card B a) :
    M.cross r E F = M.cross r F E := by
  have dir (E F : Card B a) :
      M.Knows ⊤ (E.g ⊔ F.lock r E.x) (F.g ⊔ E.lock r F.x) := by
    have p := Knows.refl (M := M) (o := ⊤) (E.ok.sup (F.ok_lock hr E.good))
    refine p.snd.fst.both (p.fst.both ?_)
    simpa using p.snd.snd.neg
  exact sub_eq_zero.mp (vanish_top.mp ((dir E F).reciprocal (dir F E)))

theorem skew (hr : B.sense r) (E F : Card B a) :
    M.toll r E F - M.toll r F E = M.width r E - M.width r F := by
  rw [M.toll_pair hr E F LR,M.toll_pair hr F E LR.symm,M.cross_comm hr]
  unfold width; ring

theorem toll_into (hr : B.sense r) (E F : Card B a) (f) :
    M.toll r (E.into f) F = M.toll r E F := by
  have apart : ((L s).comp f).Apart (R s) := by
    intro x m
    obtain ⟨y,rfl⟩ := Socket.mem_range _ |>.mp m
    rw [Socket.comp_apply]; exact LR ((L s).mem _)
  rw [M.toll_pair hr _ _ LR,M.toll_pair hr _ _ apart,Card.into_into,
    show M.cost (E.into f).g = _ from M.inPlug E.ok f]

/-- Vanishing of toll persists upon strengthening the first guard. -/
theorem toll_shrink (hr : B.sense r) {E E' : Card B a} (p : M.Knows o E.g E'.g)
    (hx : E.x = E'.x) (F : Card B a) (z : o.Vanish (M.toll r E' F)) :
    o.Vanish (M.toll r E F) := by
  let q := (F.into (R s)).lock r (plug (L s) ⋆ₑ E'.x)
  have ok : B.Ok q := (F.into _).ok_lock hr (E'.good.inPlug _)
  let A := plug (L s) ▷ E.g
  let B' := plug (L s) ▷ E'.g
  have k : M.Knows o A B' := p.inPlug _
  have l : M.toll r E F ≤ M.toll r E' F + M.delta A B' := by
    unfold toll cross
    rw [← M.inPlug E.ok (L s),← M.inPlug E'.ok (L s),
      show (E.into (L s)).x = (E'.into (L s)).x by simp [Card.into,hx]]
    change M.delta A q - _ ≤ M.delta B' q - _ + M.delta A B'
    have d := M.delta_mono k.left (k.right.sup ok) le_sup_right
    rw [M.chain] at d
    linarith [M.shrink (k.left.sup k.right) ok le_sup_right]
  (set_option backward.isDefEq.respectTransparency false in
   have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
   let qq5 := Scale.R.val (toll M r E F)
   let qq6 := Scale.R.val (delta M A B')
   let qq7 := Scale.R.val o.unit
   let qq8 := toll M r E' F
   let qq9 := Scale.R.val qq8 + qq6
   let qq10 := Tropic.Op.sub qq4 qq5 qq9
   let qq11 : (Tropic.Basis qq4) := { base := 11, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq6) (Tropic.fork qq4 1 (fun h => qq7) fun h => qq5)) (Tropic.fork qq4 3 (fun h => Scale.R.val qq8) (Tropic.fork qq4 4 (fun h => qq9)
     fun h => qq10)) }
   have qq12 := Tropic.spot_intro qq4 qq11 3 (Scale.R.val qq8) 11 rfl rfl
   have qq13 := Tropic.Lin.radd _ _ _ _ qq12 _ _ (Tropic.spot_intro qq4 qq11 0 qq6 11 rfl rfl) _ _ (Tropic.spot_intro qq4 qq11 4 qq9 11 rfl rfl) (@Eq.refl (Hy ℝ) qq9)
   have qq14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq4 qq11 5 qq10 11 rfl rfl) _ _ (Tropic.spot_intro qq4 qq11 4 qq9 11 rfl rfl) _ _ (Tropic.spot_intro qq4 qq11 2 qq5 11 rfl rfl) (Tropic.Op.subRow qq4 qq5 qq9)
   have qq15 := Tropic.Lin.ofZero _ _ true qq5 _ (Tropic.Lin.rzPlus _ _ _ qq13 _ qq14)
   have qq21 := fun (qq19 : Tropic.Good qq4 false false qq7) => @Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) qq7) (¬Tropic.Good qq4 true true qq7) (Tropic.Op.ltNot qq4 (Tropic.Step.zero qq4) qq7) (Iff.mp (@RTrop.lt G 0 o.unit)
     (@Obs.pos G o)) (Tropic.Step.of_zero qq4 qq7 true qq19)
   let qq23 := Tropic.Step.two qq4
   have qq29 := @Iff.mp (qq5 ≤ Scale.R.val (qq8 + delta M A B')) (Tropic.Good qq4 true true qq10) (Tropic.Op.leSub qq4 qq5 qq9) (@Iff.mp _ _ (@RTrop.le G _ _) l)
   have qq30 := Tropic.Lin.ofGood _ _ _ qq5 _ _ _ (Tropic.spot_intro qq4 qq11 5 qq10 11 rfl rfl) qq29
   have qq33 := @Iff.mp _ (Tropic.Good qq4 true false qq5) (@RTrop.le G 0 (toll M r E F)) (toll_nonneg M hr E F)
   have qq39 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v o.q) qq7 qq6) (@Iff.refl _) (Knows.bill k)
   have qq42 := Tropic.checked qq4 qq11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
   have qq44 := fun (qq1 : ¬Obs.Vanish o (toll M r E F)) => have qq18 := (fun (qq17 : ¬Tropic.Cmp qq4 (Scale.v o.q) qq7 qq5) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq17) :); have qq22 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction qq18) qq21 :); have qq26 := (fun (qq16 : Tropic.Promo qq4 true qq5 (Scale.R.val qq8)) => have qq24 := (Tropic.Step.cmp_link _ qq23 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq16) qq22 :);
     have qq25 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq12 _ _ (Tropic.spot_intro qq4 qq11 1 qq7 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) z) qq24 _ (@Tropic.Mag.plus qq4 qq11 _ _ (@Tropic.Mag.weak qq4 qq11 _ _ qq7 _
     (Tropic.spot_intro qq4 qq11 1 qq7 11 rfl rfl) qq5 _ (Tropic.spot_intro qq4 qq11 2 qq5 11 rfl rfl) (Classical.byContradiction qq18) qq21 (@Tropic.Mag.rootMark qq4 _)) _ (@Tropic.Mag.weak qq4 qq11 _ qq23 qq5 _
     (Tropic.spot_intro qq4 qq11 2 qq5 11 rfl rfl) _ _ qq12 (Tropic.Step.promo_cmp _ _ _ _ qq16) qq22 (@Tropic.Mag.twoMark qq4 _))) (@Tropic.checked qq4 qq11 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ qq25 :) :);
     have qq27 := (Tropic.Lin.plus _ _ _ _ _ qq15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq12 qq26) :); have qq35 := (fun (qq32 : Tropic.Good qq4 true true qq5) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq18) qq21 (Tropic.Step.sign_zero _ _ qq33 qq32) :); have qq37 := (fun (qq2 : ¬Tropic.Promo qq4 true qq5 qq6) => have qq28 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro qq4 qq11 0 qq6 11 rfl rfl) qq2 :); have qq31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) qq28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) qq30 :);
     (Tropic.Lin.finish qq4 qq11 true qq5 true (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro qq4 _ 2 qq5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
     (Tropic.Lin.plus _ _ _ _ _ qq27 _ qq31) 0 (@Tropic.checked qq4 qq11 _ 11 rfl rfl) qq35 :) :); have qq38 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq37) :); have qq40 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq4 qq11 1 qq7 11 rfl rfl) _ _ (Tropic.spot_intro qq4 qq11 2 qq5 11 rfl rfl) (Classical.byContradiction qq18) qq21 (Tropic.Mag.rootMark qq4 (Scale.v o.q)) :); have qq41 := (Tropic.Mag.weak _ _ _ qq23 _ _
     (Tropic.spot_intro qq4 qq11 2 qq5 11 rfl rfl) _ _ (Tropic.spot_intro qq4 qq11 0 qq6 11 rfl rfl) qq38 qq22 (Tropic.Mag.twoMark qq4 (Scale.v o.q)) :); have qq43 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq4 qq11 0 qq6 11 rfl rfl) _ _ (Tropic.spot_intro qq4 qq11 1 qq7 11 rfl rfl) qq39 (Tropic.Step.cmp_link _ qq23 _ _ qq38 qq22) _ (Tropic.Mag.plus _ _ _ _ qq40 _ qq41) qq42 :); (Tropic.Mag.finish _ _ qq43 :)
   exact Classical.byContradiction qq44)

theorem legal_width :
    Legal (fun a (r : Sensor a) (_ : B.sense r) (E : Card B a) => M.width r E) := by
  change Legal (fun a (r : Sensor a) (hr : B.sense r) (E : Card B a) =>
    M.pay _ (E.ok_full hr) - M.pay _ E.ok)
  exact fun I =>
          plot_fun fun J r x a =>
            plot_fun fun J_1 r x_1 a_1 =>
              plot_fun fun J_2 r_1 x_2 a_2 =>
                plot_fun fun J_3 r_2 x_3 a_3 =>
                  Plot.app
                    (Plot.app (Scale.legal_sub J_3)
                      (Plot.app
                        (Plot.app (legal_pay M J_3)
                          (Plot.app
                            (Plot.app
                              (Plot.app (Card.legal_full J_3)
                                (Plot.app (Plot.asLegal a J_3)
                                  (Plot.app (legal_ieval_const r J_3)
                                    (Plot.app (legal_ieval_const r_1 J_3)
                                      (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))
                              a_3)
                            (Plot.app (Plot.asLegal a_1 J_3)
                              (Plot.app (legal_ieval_const r_1 J_3)
                                (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))
                        (plot_proof fun i => Card.ok_full (x_3 i) (x_2 (ieval r_2 i)))))
                    (Plot.app
                      (Plot.app (legal_pay M J_3)
                        (Plot.app
                          (Plot.app (Card.legal_g J_3)
                            (Plot.app (Plot.asLegal a J_3)
                              (Plot.app (legal_ieval_const r J_3)
                                (Plot.app (legal_ieval_const r_1 J_3)
                                  (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))
                          a_3))
                      (plot_proof fun i => (x_3 i).ok))

set_option maxRecDepth 100000 in
theorem legal_toll :
    Legal (fun a (r : Sensor a) (_ : B.sense r) (E F : Card B a) => M.toll r E F) := by
  change Legal (fun a (r : Sensor a) (hr : B.sense r) (E F : Card B a) =>
    M.pay _ ((E.into (L s)).ok.sup ((F.into (R s)).ok_lock hr (E.into (L s)).good)) -
    M.pay _ E.ok - M.pay _ (F.ok_full hr))
  exact fun (I : Probe) =>
          @plot_fun.{2, 1, 2, 2} I (fun (i : Obj.El.{3} (Probe.obj I)) => Target s)
            (fun (i : Obj.El.{3} (Probe.obj I)) (x : Target s) =>
              (r : @Sensor s x) → @Budget.sense G s B x r → @Card s G B x → @Card s G B x → Scale.R G)
            (internalSpace.{2} Dyn.{1})
            (Space.hom.{2, 2} (internalSpace.{2} Dyn.{1})
              (Space.hom.{0, 2} (trivialSpace.{0} Unit)
                (Space.hom.{2, 2} Card.space
                  (Space.hom.{2, 1} Card.space (Space.witness.{1} (internalSpace.{1} Dyn.{0}))))))
            (fun (i : Obj.El.{3} (Probe.obj I)) => instLawElInternalSpaceDyn.{1} (targets s))
            (fun (i : Obj.El.{3} (Probe.obj I)) (x : Target s) =>
              @instLawForallHom.{2, 1, 2, 2} (@Sensor s x)
                (fun (r : @Sensor s x) =>
                  @Budget.sense G s B x r → @Card s G B x → @Card s G B x → Scale.R G)
                (internalSpace.{2} Dyn.{1})
                (Space.hom.{0, 2} (trivialSpace.{0} Unit)
                  (Space.hom.{2, 2} Card.space
                    (Space.hom.{2, 1} Card.space (Space.witness.{1} (internalSpace.{1} Dyn.{0})))))
                (instLawElInternalSpaceDyn.{1} (@sensors s x)) fun (x_1 : @Sensor s x) =>
                @instLawForallHom.{0, 1, 0, 2} (@Budget.sense G s B x x_1)
                  (fun (hr : @Budget.sense G s B x x_1) => @Card s G B x → @Card s G B x → Scale.R G)
                  (trivialSpace.{0} Unit)
                  (Space.hom.{2, 2} Card.space
                    (Space.hom.{2, 1} Card.space (Space.witness.{1} (internalSpace.{1} Dyn.{0}))))
                  (instLawTrivialSpaceUnit (@Budget.sense G s B x x_1))
                  fun (x_2 : @Budget.sense G s B x x_1) =>
                  (fun (x : Target s) =>
                      @instLawForallHom.{2, 1, 2, 2} (@Card s G B x)
                        (fun (E : @Card s G B x) => @Card s G B x → Scale.R G) Card.space
                        (Space.hom.{2, 1} Card.space (Space.witness.{1} (internalSpace.{1} Dyn.{0})))
                        (@Card.instLawSpace s G B x) fun (x_3 : @Card s G B x) =>
                        (fun (x : Target s) =>
                            @instLawForallHom.{2, 0, 2, 1} (@Card s G B x)
                              (fun (F : @Card s G B x) => Scale.R G) Card.space
                              (Space.witness.{1} (internalSpace.{1} Dyn.{0})) (@Card.instLawSpace s G B x)
                              fun (x : @Card s G B x) => Scale.instLawRWitnessInternalSpaceDyn G)
                          x)
                    x)
            (fun (i : Obj.El.{3} (Probe.obj I)) (a : Target s) (r : @Sensor s a)
                (hr : @Budget.sense G s B a r) (E F : @Card s G B a) =>
              @HSub.hSub.{0, 0, 0} (Scale.R G) (Scale.R G) (Scale.R G)
                (@instHSub.{0} (Scale.R G)
                  (@SubNegMonoid.toSub.{0} (Scale.R G)
                    (@AddGroup.toSubNegMonoid.{0} (Scale.R G)
                      (@AddGroupWithOne.toAddGroup.{0} (Scale.R G)
                        (@Ring.toAddGroupWithOne.{0} (Scale.R G)
                          (@DivisionRing.toRing.{0} (Scale.R G)
                            (@Field.toDivisionRing.{0} (Scale.R G) (@Scale.instFieldR G))))))))
                (@HSub.hSub.{0, 0, 0} (Scale.R G) (Scale.R G) (Scale.R G)
                  (@instHSub.{0} (Scale.R G)
                    (@SubNegMonoid.toSub.{0} (Scale.R G)
                      (@AddGroup.toSubNegMonoid.{0} (Scale.R G)
                        (@AddGroupWithOne.toAddGroup.{0} (Scale.R G)
                          (@Ring.toAddGroupWithOne.{0} (Scale.R G)
                            (@DivisionRing.toRing.{0} (Scale.R G)
                              (@Field.toDivisionRing.{0} (Scale.R G) (@Scale.instFieldR G))))))))
                  (@pay s G B M
                    (@max.{1} (Guard s)
                      (@SemilatticeSup.toMax.{1} (Guard s) (@instSemilatticeSupElHFinset.{1} (claims s)))
                      (@Card.g s G B a (@Card.into s G B a E (L s)))
                      (@Card.lock s G B a (@Card.into s G B a F (R s)) r
                        (@Card.x s G B a (@Card.into s G B a E (L s)))))
                    (@Budget.Ok.sup s G B (@Card.g s G B a (@Card.into s G B a E (L s)))
                      (@Card.lock s G B a (@Card.into s G B a F (R s)) r
                        (@Card.x s G B a (@Card.into s G B a E (L s))))
                      (@Card.ok s G B a (@Card.into s G B a E (L s)))
                      (@Card.ok_lock s G B a (@Card.into s G B a F (R s)) r hr
                        (@Card.x s G B a (@Card.into s G B a E (L s)))
                        (@Card.good s G B a (@Card.into s G B a E (L s))))))
                  (@pay s G B M (@Card.g s G B a E) (@Card.ok s G B a E)))
                (@pay s G B M (@Card.full s G B a F r) (@Card.ok_full s G B a F r hr)))
            fun (J : Probe) (r : Obj.El.{3} (Arr.{3, 3} (Probe.obj J) (Probe.obj I)))
              (x : Obj.El.{3} (Probe.obj J) → Target s)
              (a :
                @Plot.{2, 2} J (fun (i : Obj.El.{3} (Probe.obj J)) => Target s) (internalSpace.{2} Dyn.{1})
                  (fun (i : Obj.El.{3} (Probe.obj J)) => instLawElInternalSpaceDyn.{1} (targets s)) x) =>
            @plot_fun.{2, 1, 2, 2} J (fun (i : Obj.El.{3} (Probe.obj J)) => @Sensor s (x i))
              (fun (i : Obj.El.{3} (Probe.obj J)) (x_1 : @Sensor s (x i)) =>
                @Budget.sense G s B (x i) x_1 → @Card s G B (x i) → @Card s G B (x i) → Scale.R G)
              (internalSpace.{2} Dyn.{1})
              (Space.hom.{0, 2} (trivialSpace.{0} Unit)
                (Space.hom.{2, 2} Card.space
                  (Space.hom.{2, 1} Card.space (Space.witness.{1} (internalSpace.{1} Dyn.{0})))))
              (fun (i : Obj.El.{3} (Probe.obj J)) => instLawElInternalSpaceDyn.{1} (@sensors s (x i)))
              (fun (i : Obj.El.{3} (Probe.obj J)) (x_1 : @Sensor s (x i)) =>
                @instLawForallHom.{0, 1, 0, 2} (@Budget.sense G s B (x i) x_1)
                  (fun (hr : @Budget.sense G s B (x i) x_1) =>
                    @Card s G B (x i) → @Card s G B (x i) → Scale.R G)
                  (trivialSpace.{0} Unit)
                  (Space.hom.{2, 2} Card.space
                    (Space.hom.{2, 1} Card.space (Space.witness.{1} (internalSpace.{1} Dyn.{0}))))
                  (instLawTrivialSpaceUnit (@Budget.sense G s B (x i) x_1))
                  fun (x_2 : @Budget.sense G s B (x i) x_1) =>
                  (fun (i : Obj.El.{3} (Probe.obj J)) =>
                      @instLawForallHom.{2, 1, 2, 2} (@Card s G B (x i))
                        (fun (E : @Card s G B (x i)) => @Card s G B (x i) → Scale.R G) Card.space
                        (Space.hom.{2, 1} Card.space (Space.witness.{1} (internalSpace.{1} Dyn.{0})))
                        (@Card.instLawSpace s G B (x i)) fun (x_3 : @Card s G B (x i)) =>
                        (fun (i : Obj.El.{3} (Probe.obj J)) =>
                            @instLawForallHom.{2, 0, 2, 1} (@Card s G B (x i))
                              (fun (F : @Card s G B (x i)) => Scale.R G) Card.space
                              (Space.witness.{1} (internalSpace.{1} Dyn.{0}))
                              (@Card.instLawSpace s G B (x i)) fun (x : @Card s G B (x i)) =>
                              Scale.instLawRWitnessInternalSpaceDyn G)
                          i)
                    i)
              (fun (i : Obj.El.{3} (Probe.obj J)) (r : @Sensor s (x i)) (hr : @Budget.sense G s B (x i) r)
                  (E F : @Card s G B (x i)) =>
                @HSub.hSub.{0, 0, 0} (Scale.R G) (Scale.R G) (Scale.R G)
                  (@instHSub.{0} (Scale.R G)
                    (@SubNegMonoid.toSub.{0} (Scale.R G)
                      (@AddGroup.toSubNegMonoid.{0} (Scale.R G)
                        (@AddGroupWithOne.toAddGroup.{0} (Scale.R G)
                          (@Ring.toAddGroupWithOne.{0} (Scale.R G)
                            (@DivisionRing.toRing.{0} (Scale.R G)
                              (@Field.toDivisionRing.{0} (Scale.R G) (@Scale.instFieldR G))))))))
                  (@HSub.hSub.{0, 0, 0} (Scale.R G) (Scale.R G) (Scale.R G)
                    (@instHSub.{0} (Scale.R G)
                      (@SubNegMonoid.toSub.{0} (Scale.R G)
                        (@AddGroup.toSubNegMonoid.{0} (Scale.R G)
                          (@AddGroupWithOne.toAddGroup.{0} (Scale.R G)
                            (@Ring.toAddGroupWithOne.{0} (Scale.R G)
                              (@DivisionRing.toRing.{0} (Scale.R G)
                                (@Field.toDivisionRing.{0} (Scale.R G) (@Scale.instFieldR G))))))))
                    (@pay s G B M
                      (@max.{1} (Guard s)
                        (@SemilatticeSup.toMax.{1} (Guard s) (@instSemilatticeSupElHFinset.{1} (claims s)))
                        (@Card.g s G B (x i) (@Card.into s G B (x i) E (L s)))
                        (@Card.lock s G B (x i) (@Card.into s G B (x i) F (R s)) r
                          (@Card.x s G B (x i) (@Card.into s G B (x i) E (L s)))))
                      (@Budget.Ok.sup s G B (@Card.g s G B (x i) (@Card.into s G B (x i) E (L s)))
                        (@Card.lock s G B (x i) (@Card.into s G B (x i) F (R s)) r
                          (@Card.x s G B (x i) (@Card.into s G B (x i) E (L s))))
                        (@Card.ok s G B (x i) (@Card.into s G B (x i) E (L s)))
                        (@Card.ok_lock s G B (x i) (@Card.into s G B (x i) F (R s)) r hr
                          (@Card.x s G B (x i) (@Card.into s G B (x i) E (L s)))
                          (@Card.good s G B (x i) (@Card.into s G B (x i) E (L s))))))
                    (@pay s G B M (@Card.g s G B (x i) E) (@Card.ok s G B (x i) E)))
                  (@pay s G B M (@Card.full s G B (x i) F r) (@Card.ok_full s G B (x i) F r hr)))
              fun (J_1 : Probe) (r : Obj.El.{3} (Arr.{3, 3} (Probe.obj J_1) (Probe.obj J)))
                (x_1 :
                  (j : Obj.El.{3} (Probe.obj J_1)) →
                    @Sensor s (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r j)))
                (a_1 :
                  @Plot.{2, 2} J_1
                    (fun (i : Obj.El.{3} (Probe.obj J_1)) =>
                      @Sensor s (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)))
                    (internalSpace.{2} Dyn.{1})
                    (fun (i : Obj.El.{3} (Probe.obj J_1)) =>
                      instLawElInternalSpaceDyn.{1}
                        (@sensors s (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i))))
                    x_1) =>
              @plot_fun.{0, 1, 0, 2} J_1
                (fun (i : Obj.El.{3} (Probe.obj J_1)) =>
                  @Budget.sense G s B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)) (x_1 i))
                (fun (i : Obj.El.{3} (Probe.obj J_1))
                    (x_2 :
                      @Budget.sense G s B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)) (x_1 i)) =>
                  @Card s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)) →
                    @Card s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)) → Scale.R G)
                (trivialSpace.{0} Unit)
                (Space.hom.{2, 2} Card.space
                  (Space.hom.{2, 1} Card.space (Space.witness.{1} (internalSpace.{1} Dyn.{0}))))
                (fun (i : Obj.El.{3} (Probe.obj J_1)) =>
                  instLawTrivialSpaceUnit
                    (@Budget.sense G s B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)) (x_1 i)))
                (fun (i : Obj.El.{3} (Probe.obj J_1))
                    (x_2 :
                      @Budget.sense G s B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)) (x_1 i)) =>
                  @instLawForallHom.{2, 1, 2, 2}
                    (@Card s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)))
                    (fun (E : @Card s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i))) =>
                      @Card s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)) → Scale.R G)
                    Card.space (Space.hom.{2, 1} Card.space (Space.witness.{1} (internalSpace.{1} Dyn.{0})))
                    (@Card.instLawSpace s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)))
                    fun (x_3 : @Card s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i))) =>
                    (fun (i : Obj.El.{3} (Probe.obj J_1)) =>
                        @instLawForallHom.{2, 0, 2, 1}
                          (@Card s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)))
                          (fun (F : @Card s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i))) =>
                            Scale.R G)
                          Card.space (Space.witness.{1} (internalSpace.{1} Dyn.{0}))
                          (@Card.instLawSpace s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)))
                          fun (x : @Card s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i))) =>
                          Scale.instLawRWitnessInternalSpaceDyn G)
                      i)
                (fun (i : Obj.El.{3} (Probe.obj J_1))
                    (hr : @Budget.sense G s B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)) (x_1 i))
                    (E F : @Card s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i))) =>
                  @HSub.hSub.{0, 0, 0} (Scale.R G) (Scale.R G) (Scale.R G)
                    (@instHSub.{0} (Scale.R G)
                      (@SubNegMonoid.toSub.{0} (Scale.R G)
                        (@AddGroup.toSubNegMonoid.{0} (Scale.R G)
                          (@AddGroupWithOne.toAddGroup.{0} (Scale.R G)
                            (@Ring.toAddGroupWithOne.{0} (Scale.R G)
                              (@DivisionRing.toRing.{0} (Scale.R G)
                                (@Field.toDivisionRing.{0} (Scale.R G) (@Scale.instFieldR G))))))))
                    (@HSub.hSub.{0, 0, 0} (Scale.R G) (Scale.R G) (Scale.R G)
                      (@instHSub.{0} (Scale.R G)
                        (@SubNegMonoid.toSub.{0} (Scale.R G)
                          (@AddGroup.toSubNegMonoid.{0} (Scale.R G)
                            (@AddGroupWithOne.toAddGroup.{0} (Scale.R G)
                              (@Ring.toAddGroupWithOne.{0} (Scale.R G)
                                (@DivisionRing.toRing.{0} (Scale.R G)
                                  (@Field.toDivisionRing.{0} (Scale.R G) (@Scale.instFieldR G))))))))
                      (@pay s G B M
                        (@max.{1} (Guard s)
                          (@SemilatticeSup.toMax.{1} (Guard s)
                            (@instSemilatticeSupElHFinset.{1} (claims s)))
                          (@Card.g s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i))
                            (@Card.into s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)) E
                              (L s)))
                          (@Card.lock s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i))
                            (@Card.into s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)) F (R s))
                            (x_1 i)
                            (@Card.x s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i))
                              (@Card.into s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)) E
                                (L s)))))
                        (@Budget.Ok.sup s G B
                          (@Card.g s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i))
                            (@Card.into s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)) E
                              (L s)))
                          (@Card.lock s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i))
                            (@Card.into s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)) F (R s))
                            (x_1 i)
                            (@Card.x s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i))
                              (@Card.into s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)) E
                                (L s))))
                          (@Card.ok s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i))
                            (@Card.into s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)) E
                              (L s)))
                          (@Card.ok_lock s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i))
                            (@Card.into s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)) F (R s))
                            (x_1 i) hr
                            (@Card.x s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i))
                              (@Card.into s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)) E
                                (L s)))
                            (@Card.good s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i))
                              (@Card.into s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)) E
                                (L s))))))
                      (@pay s G B M (@Card.g s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)) E)
                        (@Card.ok s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)) E)))
                    (@pay s G B M
                      (@Card.full s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)) F (x_1 i))
                      (@Card.ok_full s G B (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)) F (x_1 i)
                        hr)))
                fun (J_2 : Probe) (r_1 : Obj.El.{3} (Arr.{3, 3} (Probe.obj J_2) (Probe.obj J_1)))
                  (x_2 :
                    ∀ (j : Obj.El.{3} (Probe.obj J_2)),
                      @Budget.sense G s B
                        (x
                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 j)))
                        (x_1 (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 j)))
                  (a_2 :
                    @Plot.{0, 0} J_2
                      (fun (i : Obj.El.{3} (Probe.obj J_2)) =>
                        @Budget.sense G s B
                          (x
                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                          (x_1 (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                      (trivialSpace.{0} Unit)
                      (fun (i : Obj.El.{3} (Probe.obj J_2)) =>
                        instLawTrivialSpaceUnit
                          (@Budget.sense G s B
                            (x
                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                            (x_1 (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i))))
                      x_2) =>
                @plot_fun.{2, 1, 2, 2} J_2
                  (fun (i : Obj.El.{3} (Probe.obj J_2)) =>
                    @Card s G B
                      (x
                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i))))
                  (fun (i : Obj.El.{3} (Probe.obj J_2))
                      (x_3 :
                        @Card s G B
                          (x
                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))) =>
                    @Card s G B
                        (x
                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i))) →
                      Scale.R G)
                  Card.space (Space.hom.{2, 1} Card.space (Space.witness.{1} (internalSpace.{1} Dyn.{0})))
                  (fun (i : Obj.El.{3} (Probe.obj J_2)) =>
                    @Card.instLawSpace s G B
                      (x
                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i))))
                  (fun (i : Obj.El.{3} (Probe.obj J_2))
                      (x_3 :
                        @Card s G B
                          (x
                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))) =>
                    @instLawForallHom.{2, 0, 2, 1}
                      (@Card s G B
                        (x
                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i))))
                      (fun
                          (F :
                            @Card s G B
                              (x
                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))) =>
                        Scale.R G)
                      Card.space (Space.witness.{1} (internalSpace.{1} Dyn.{0}))
                      (@Card.instLawSpace s G B
                        (x
                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i))))
                      fun
                        (x :
                          @Card s G B
                            (x
                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))) =>
                      Scale.instLawRWitnessInternalSpaceDyn G)
                  (fun (i : Obj.El.{3} (Probe.obj J_2))
                      (E F :
                        @Card s G B
                          (x
                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))) =>
                    @HSub.hSub.{0, 0, 0} (Scale.R G) (Scale.R G) (Scale.R G)
                      (@instHSub.{0} (Scale.R G)
                        (@SubNegMonoid.toSub.{0} (Scale.R G)
                          (@AddGroup.toSubNegMonoid.{0} (Scale.R G)
                            (@AddGroupWithOne.toAddGroup.{0} (Scale.R G)
                              (@Ring.toAddGroupWithOne.{0} (Scale.R G)
                                (@DivisionRing.toRing.{0} (Scale.R G)
                                  (@Field.toDivisionRing.{0} (Scale.R G) (@Scale.instFieldR G))))))))
                      (@HSub.hSub.{0, 0, 0} (Scale.R G) (Scale.R G) (Scale.R G)
                        (@instHSub.{0} (Scale.R G)
                          (@SubNegMonoid.toSub.{0} (Scale.R G)
                            (@AddGroup.toSubNegMonoid.{0} (Scale.R G)
                              (@AddGroupWithOne.toAddGroup.{0} (Scale.R G)
                                (@Ring.toAddGroupWithOne.{0} (Scale.R G)
                                  (@DivisionRing.toRing.{0} (Scale.R G)
                                    (@Field.toDivisionRing.{0} (Scale.R G) (@Scale.instFieldR G))))))))
                        (@pay s G B M
                          (@max.{1} (Guard s)
                            (@SemilatticeSup.toMax.{1} (Guard s)
                              (@instSemilatticeSupElHFinset.{1} (claims s)))
                            (@Card.g s G B
                              (x
                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                              (@Card.into s G B
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                                E (L s)))
                            (@Card.lock s G B
                              (x
                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                              (@Card.into s G B
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                                F (R s))
                              (x_1 (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i))
                              (@Card.x s G B
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                                (@Card.into s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                                  E (L s)))))
                          (@Budget.Ok.sup s G B
                            (@Card.g s G B
                              (x
                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                              (@Card.into s G B
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                                E (L s)))
                            (@Card.lock s G B
                              (x
                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                              (@Card.into s G B
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                                F (R s))
                              (x_1 (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i))
                              (@Card.x s G B
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                                (@Card.into s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                                  E (L s))))
                            (@Card.ok s G B
                              (x
                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                              (@Card.into s G B
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                                E (L s)))
                            (@Card.ok_lock s G B
                              (x
                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                              (@Card.into s G B
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                                F (R s))
                              (x_1 (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)) (x_2 i)
                              (@Card.x s G B
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                                (@Card.into s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                                  E (L s)))
                              (@Card.good s G B
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                                (@Card.into s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                                  E (L s))))))
                        (@pay s G B M
                          (@Card.g s G B
                            (x
                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                            E)
                          (@Card.ok s G B
                            (x
                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                            E)))
                      (@pay s G B M
                        (@Card.full s G B
                          (x
                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                          F (x_1 (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                        (@Card.ok_full s G B
                          (x
                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)))
                          F (x_1 (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 i)) (x_2 i))))
                  fun (J_3 : Probe) (r_2 : Obj.El.{3} (Arr.{3, 3} (Probe.obj J_3) (Probe.obj J_2)))
                    (x_3 :
                      (j : Obj.El.{3} (Probe.obj J_3)) →
                        @Card s G B
                          (x
                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 j)))))
                    (a_3 :
                      @Plot.{2, 2} J_3
                        (fun (i : Obj.El.{3} (Probe.obj J_3)) =>
                          @Card s G B
                            (x
                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i)))))
                        Card.space
                        (fun (i : Obj.El.{3} (Probe.obj J_3)) =>
                          @Card.instLawSpace s G B
                            (x
                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i)))))
                        x_3) =>
                  @plot_fun.{2, 0, 2, 1} J_3
                    (fun (i : Obj.El.{3} (Probe.obj J_3)) =>
                      @Card s G B
                        (x
                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i)))))
                    (fun (i : Obj.El.{3} (Probe.obj J_3))
                        (x :
                          @Card s G B
                            (x
                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))) =>
                      Scale.R G)
                    Card.space (Space.witness.{1} (internalSpace.{1} Dyn.{0}))
                    (fun (i : Obj.El.{3} (Probe.obj J_3)) =>
                      @Card.instLawSpace s G B
                        (x
                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i)))))
                    (fun (i : Obj.El.{3} (Probe.obj J_3))
                        (x :
                          @Card s G B
                            (x
                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))) =>
                      Scale.instLawRWitnessInternalSpaceDyn G)
                    (fun (i : Obj.El.{3} (Probe.obj J_3))
                        (F :
                          @Card s G B
                            (x
                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))) =>
                      @HSub.hSub.{0, 0, 0} (Scale.R G) (Scale.R G) (Scale.R G)
                        (@instHSub.{0} (Scale.R G)
                          (@SubNegMonoid.toSub.{0} (Scale.R G)
                            (@AddGroup.toSubNegMonoid.{0} (Scale.R G)
                              (@AddGroupWithOne.toAddGroup.{0} (Scale.R G)
                                (@Ring.toAddGroupWithOne.{0} (Scale.R G)
                                  (@DivisionRing.toRing.{0} (Scale.R G)
                                    (@Field.toDivisionRing.{0} (Scale.R G) (@Scale.instFieldR G))))))))
                        (@HSub.hSub.{0, 0, 0} (Scale.R G) (Scale.R G) (Scale.R G)
                          (@instHSub.{0} (Scale.R G)
                            (@SubNegMonoid.toSub.{0} (Scale.R G)
                              (@AddGroup.toSubNegMonoid.{0} (Scale.R G)
                                (@AddGroupWithOne.toAddGroup.{0} (Scale.R G)
                                  (@Ring.toAddGroupWithOne.{0} (Scale.R G)
                                    (@DivisionRing.toRing.{0} (Scale.R G)
                                      (@Field.toDivisionRing.{0} (Scale.R G) (@Scale.instFieldR G))))))))
                          (@pay s G B M
                            (@max.{1} (Guard s)
                              (@SemilatticeSup.toMax.{1} (Guard s)
                                (@instSemilatticeSupElHFinset.{1} (claims s)))
                              (@Card.g s G B
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))
                                (@Card.into s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))
                                  (x_3 i) (L s)))
                              (@Card.lock s G B
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))
                                (@Card.into s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))
                                  F (R s))
                                (x_1
                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i)))
                                (@Card.x s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))
                                  (@Card.into s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))
                                    (x_3 i) (L s)))))
                            (@Budget.Ok.sup s G B
                              (@Card.g s G B
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))
                                (@Card.into s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))
                                  (x_3 i) (L s)))
                              (@Card.lock s G B
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))
                                (@Card.into s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))
                                  F (R s))
                                (x_1
                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i)))
                                (@Card.x s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))
                                  (@Card.into s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))
                                    (x_3 i) (L s))))
                              (@Card.ok s G B
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))
                                (@Card.into s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))
                                  (x_3 i) (L s)))
                              (@Card.ok_lock s G B
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))
                                (@Card.into s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))
                                  F (R s))
                                (x_1
                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i)))
                                (x_2 (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))
                                (@Card.x s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))
                                  (@Card.into s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))
                                    (x_3 i) (L s)))
                                (@Card.good s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))
                                  (@Card.into s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))
                                    (x_3 i) (L s))))))
                          (@pay s G B M
                            (@Card.g s G B
                              (x
                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))
                              (x_3 i))
                            (@Card.ok s G B
                              (x
                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))
                              (x_3 i))))
                        (@pay s G B M
                          (@Card.full s G B
                            (x
                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))
                            F
                            (x_1
                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))
                          (@Card.ok_full s G B
                            (x
                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i))))
                            F
                            (x_1
                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i)))
                            (x_2 (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i)))))
                    fun (J_4 : Probe) (r_3 : Obj.El.{3} (Arr.{3, 3} (Probe.obj J_4) (Probe.obj J_3)))
                      (x_4 :
                        (j : Obj.El.{3} (Probe.obj J_4)) →
                          @Card s G B
                            (x
                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 j))))))
                      (a_4 :
                        @Plot.{2, 2} J_4
                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                            @Card s G B
                              (x
                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))))
                          Card.space
                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                            @Card.instLawSpace s G B
                              (x
                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))))
                          x_4) =>
                    @Plot.app.{1, 0, 1, 1} J_4 (fun (i : Obj.El.{3} (Probe.obj J_4)) => Scale.R G)
                      (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Scale.R G) => Scale.R G)
                      (Space.witness.{1} (internalSpace.{1} Dyn.{0}))
                      (Space.witness.{1} (internalSpace.{1} Dyn.{0}))
                      (fun (i : Obj.El.{3} (Probe.obj J_4)) => Scale.instLawRWitnessInternalSpaceDyn G)
                      (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Scale.R G) =>
                        Scale.instLawRWitnessInternalSpaceDyn G)
                      (fun (i : Obj.El.{3} (Probe.obj J_4)) (y : Scale.R G) =>
                        @HSub.hSub.{0, 0, 0} (Scale.R G) (Scale.R G) (Scale.R G)
                          (@instHSub.{0} (Scale.R G)
                            (@SubNegMonoid.toSub.{0} (Scale.R G)
                              (@AddGroup.toSubNegMonoid.{0} (Scale.R G)
                                (@AddGroupWithOne.toAddGroup.{0} (Scale.R G)
                                  (@Ring.toAddGroupWithOne.{0} (Scale.R G)
                                    (@DivisionRing.toRing.{0} (Scale.R G)
                                      (@Field.toDivisionRing.{0} (Scale.R G) (@Scale.instFieldR G))))))))
                          (@HSub.hSub.{0, 0, 0} (Scale.R G) (Scale.R G) (Scale.R G)
                            (@instHSub.{0} (Scale.R G)
                              (@SubNegMonoid.toSub.{0} (Scale.R G)
                                (@AddGroup.toSubNegMonoid.{0} (Scale.R G)
                                  (@AddGroupWithOne.toAddGroup.{0} (Scale.R G)
                                    (@Ring.toAddGroupWithOne.{0} (Scale.R G)
                                      (@DivisionRing.toRing.{0} (Scale.R G)
                                        (@Field.toDivisionRing.{0} (Scale.R G) (@Scale.instFieldR G))))))))
                            (@pay s G B M
                              (@max.{1} (Guard s)
                                (@SemilatticeSup.toMax.{1} (Guard s)
                                  (@instSemilatticeSupElHFinset.{1} (claims s)))
                                (@Card.g s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                  (@Card.into s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s)))
                                (@Card.lock s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                  (@Card.into s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (x_4 i) (R s))
                                  (x_1
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                  (@Card.x s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s)))))
                              (@Budget.Ok.sup s G B
                                (@Card.g s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                  (@Card.into s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s)))
                                (@Card.lock s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                  (@Card.into s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (x_4 i) (R s))
                                  (x_1
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                  (@Card.x s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s))))
                                (@Card.ok s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                  (@Card.into s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s)))
                                (@Card.ok_lock s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                  (@Card.into s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (x_4 i) (R s))
                                  (x_1
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                  (x_2
                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))
                                  (@Card.x s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s)))
                                  (@Card.good s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s))))))
                            (@pay s G B M
                              (@Card.g s G B
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))
                              (@Card.ok s G B
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                          y)
                      (@Plot.app.{1, 0, 1, 1} J_4 (fun (i : Obj.El.{3} (Probe.obj J_4)) => Scale.R G)
                        (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Scale.R G) => Scale.R G → Scale.R G)
                        (Space.witness.{1} (internalSpace.{1} Dyn.{0}))
                        (Space.hom.{1, 1} (Space.witness.{1} (internalSpace.{1} Dyn.{0}))
                          (Space.witness.{1} (internalSpace.{1} Dyn.{0})))
                        (fun (i : Obj.El.{3} (Probe.obj J_4)) => Scale.instLawRWitnessInternalSpaceDyn G)
                        (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Scale.R G) =>
                          @instLawForallHom.{1, 0, 1, 1} (Scale.R G) (fun (y : Scale.R G) => Scale.R G)
                            (Space.witness.{1} (internalSpace.{1} Dyn.{0}))
                            (Space.witness.{1} (internalSpace.{1} Dyn.{0}))
                            (Scale.instLawRWitnessInternalSpaceDyn G) fun (x_5 : Scale.R G) =>
                            (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Scale.R G) =>
                                Scale.instLawRWitnessInternalSpaceDyn G)
                              i x)
                        (fun (x : Obj.El.{3} (Probe.obj J_4)) (x_5 y : Scale.R G) =>
                          @HSub.hSub.{0, 0, 0} (Scale.R G) (Scale.R G) (Scale.R G)
                            (@instHSub.{0} (Scale.R G)
                              (@SubNegMonoid.toSub.{0} (Scale.R G)
                                (@AddGroup.toSubNegMonoid.{0} (Scale.R G)
                                  (@AddGroupWithOne.toAddGroup.{0} (Scale.R G)
                                    (@Ring.toAddGroupWithOne.{0} (Scale.R G)
                                      (@DivisionRing.toRing.{0} (Scale.R G)
                                        (@Field.toDivisionRing.{0} (Scale.R G) (@Scale.instFieldR G))))))))
                            x_5 y)
                        (@Scale.legal_sub G J_4)
                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                          @HSub.hSub.{0, 0, 0} (Scale.R G) (Scale.R G) (Scale.R G)
                            (@instHSub.{0} (Scale.R G)
                              (@SubNegMonoid.toSub.{0} (Scale.R G)
                                (@AddGroup.toSubNegMonoid.{0} (Scale.R G)
                                  (@AddGroupWithOne.toAddGroup.{0} (Scale.R G)
                                    (@Ring.toAddGroupWithOne.{0} (Scale.R G)
                                      (@DivisionRing.toRing.{0} (Scale.R G)
                                        (@Field.toDivisionRing.{0} (Scale.R G) (@Scale.instFieldR G))))))))
                            (@pay s G B M
                              (@max.{1} (Guard s)
                                (@SemilatticeSup.toMax.{1} (Guard s)
                                  (@instSemilatticeSupElHFinset.{1} (claims s)))
                                (@Card.g s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                  (@Card.into s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s)))
                                (@Card.lock s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                  (@Card.into s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (x_4 i) (R s))
                                  (x_1
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                  (@Card.x s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s)))))
                              (@Budget.Ok.sup s G B
                                (@Card.g s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                  (@Card.into s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s)))
                                (@Card.lock s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                  (@Card.into s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (x_4 i) (R s))
                                  (x_1
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                  (@Card.x s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s))))
                                (@Card.ok s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                  (@Card.into s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s)))
                                (@Card.ok_lock s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                  (@Card.into s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (x_4 i) (R s))
                                  (x_1
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                  (x_2
                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))
                                  (@Card.x s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s)))
                                  (@Card.good s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s))))))
                            (@pay s G B M
                              (@Card.g s G B
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))
                              (@Card.ok s G B
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                        (@Plot.app.{1, 0, 1, 1} J_4 (fun (i : Obj.El.{3} (Probe.obj J_4)) => Scale.R G)
                          (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Scale.R G) => Scale.R G)
                          (Space.witness.{1} (internalSpace.{1} Dyn.{0}))
                          (Space.witness.{1} (internalSpace.{1} Dyn.{0}))
                          (fun (i : Obj.El.{3} (Probe.obj J_4)) => Scale.instLawRWitnessInternalSpaceDyn G)
                          (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Scale.R G) =>
                            Scale.instLawRWitnessInternalSpaceDyn G)
                          (fun (i : Obj.El.{3} (Probe.obj J_4)) (y : Scale.R G) =>
                            @HSub.hSub.{0, 0, 0} (Scale.R G) (Scale.R G) (Scale.R G)
                              (@instHSub.{0} (Scale.R G)
                                (@SubNegMonoid.toSub.{0} (Scale.R G)
                                  (@AddGroup.toSubNegMonoid.{0} (Scale.R G)
                                    (@AddGroupWithOne.toAddGroup.{0} (Scale.R G)
                                      (@Ring.toAddGroupWithOne.{0} (Scale.R G)
                                        (@DivisionRing.toRing.{0} (Scale.R G)
                                          (@Field.toDivisionRing.{0} (Scale.R G)
                                            (@Scale.instFieldR G))))))))
                              (@pay s G B M
                                (@max.{1} (Guard s)
                                  (@SemilatticeSup.toMax.{1} (Guard s)
                                    (@instSemilatticeSupElHFinset.{1} (claims s)))
                                  (@Card.g s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s)))
                                  (@Card.lock s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_4 i) (R s))
                                    (x_1
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                    (@Card.x s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (@Card.into s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                        (L s)))))
                                (@Budget.Ok.sup s G B
                                  (@Card.g s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s)))
                                  (@Card.lock s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_4 i) (R s))
                                    (x_1
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                    (@Card.x s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (@Card.into s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s))))
                                  (@Card.ok s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s)))
                                  (@Card.ok_lock s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_4 i) (R s))
                                    (x_1
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                    (x_2
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))
                                    (@Card.x s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (@Card.into s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s)))
                                    (@Card.good s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (@Card.into s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                        (L s))))))
                              y)
                          (@Plot.app.{1, 0, 1, 1} J_4 (fun (i : Obj.El.{3} (Probe.obj J_4)) => Scale.R G)
                            (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Scale.R G) => Scale.R G → Scale.R G)
                            (Space.witness.{1} (internalSpace.{1} Dyn.{0}))
                            (Space.hom.{1, 1} (Space.witness.{1} (internalSpace.{1} Dyn.{0}))
                              (Space.witness.{1} (internalSpace.{1} Dyn.{0})))
                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                              Scale.instLawRWitnessInternalSpaceDyn G)
                            (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Scale.R G) =>
                              @instLawForallHom.{1, 0, 1, 1} (Scale.R G) (fun (y : Scale.R G) => Scale.R G)
                                (Space.witness.{1} (internalSpace.{1} Dyn.{0}))
                                (Space.witness.{1} (internalSpace.{1} Dyn.{0}))
                                (Scale.instLawRWitnessInternalSpaceDyn G) fun (x_5 : Scale.R G) =>
                                (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Scale.R G) =>
                                    Scale.instLawRWitnessInternalSpaceDyn G)
                                  i x)
                            (fun (x : Obj.El.{3} (Probe.obj J_4)) (x_5 y : Scale.R G) =>
                              @HSub.hSub.{0, 0, 0} (Scale.R G) (Scale.R G) (Scale.R G)
                                (@instHSub.{0} (Scale.R G)
                                  (@SubNegMonoid.toSub.{0} (Scale.R G)
                                    (@AddGroup.toSubNegMonoid.{0} (Scale.R G)
                                      (@AddGroupWithOne.toAddGroup.{0} (Scale.R G)
                                        (@Ring.toAddGroupWithOne.{0} (Scale.R G)
                                          (@DivisionRing.toRing.{0} (Scale.R G)
                                            (@Field.toDivisionRing.{0} (Scale.R G)
                                              (@Scale.instFieldR G))))))))
                                x_5 y)
                            (@Scale.legal_sub G J_4)
                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                              @pay s G B M
                                (@max.{1} (Guard s)
                                  (@SemilatticeSup.toMax.{1} (Guard s)
                                    (@instSemilatticeSupElHFinset.{1} (claims s)))
                                  (@Card.g s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s)))
                                  (@Card.lock s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_4 i) (R s))
                                    (x_1
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                    (@Card.x s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (@Card.into s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                        (L s)))))
                                (@Budget.Ok.sup s G B
                                  (@Card.g s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s)))
                                  (@Card.lock s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_4 i) (R s))
                                    (x_1
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                    (@Card.x s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (@Card.into s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s))))
                                  (@Card.ok s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s)))
                                  (@Card.ok_lock s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_4 i) (R s))
                                    (x_1
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                    (x_2
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))
                                    (@Card.x s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (@Card.into s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s)))
                                    (@Card.good s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (@Card.into s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                        (L s))))))
                            (@Plot.app.{0, 0, 0, 1} J_4
                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                @Budget.Ok s G B
                                  (@max.{1} (Guard s)
                                    (@SemilatticeSup.toMax.{1} (Guard s)
                                      (@instSemilatticeSupElHFinset.{1} (claims s)))
                                    (@Card.g s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (@Card.into s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s)))
                                    (@Card.lock s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (@Card.into s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (x_4 i) (R s))
                                      (x_1
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                      (@Card.x s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (@Card.into s G B
                                          (x
                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                          (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                          (L s))))))
                              (fun (i : Obj.El.{3} (Probe.obj J_4))
                                  (x :
                                    @Budget.Ok s G B
                                      (@max.{1} (Guard s)
                                        (@SemilatticeSup.toMax.{1} (Guard s)
                                          (@instSemilatticeSupElHFinset.{1} (claims s)))
                                        (@Card.g s G B
                                          (x
                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                          (@Card.into s G B
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i)))))
                                            (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                            (L s)))
                                        (@Card.lock s G B
                                          (x
                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                          (@Card.into s G B
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i)))))
                                            (x_4 i) (R s))
                                          (x_1
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                          (@Card.x s G B
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i)))))
                                            (@Card.into s G B
                                              (x
                                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                        i)))))
                                              (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                              (L s)))))) =>
                                Scale.R G)
                              (trivialSpace.{0} Unit) (Space.witness.{1} (internalSpace.{1} Dyn.{0}))
                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                instLawTrivialSpaceUnit
                                  (@Budget.Ok s G B
                                    (@max.{1} (Guard s)
                                      (@SemilatticeSup.toMax.{1} (Guard s)
                                        (@instSemilatticeSupElHFinset.{1} (claims s)))
                                      (@Card.g s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (@Card.into s G B
                                          (x
                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                          (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                          (L s)))
                                      (@Card.lock s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (@Card.into s G B
                                          (x
                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                          (x_4 i) (R s))
                                        (x_1
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                        (@Card.x s G B
                                          (x
                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                          (@Card.into s G B
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i)))))
                                            (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                            (L s)))))))
                              (fun (i : Obj.El.{3} (Probe.obj J_4))
                                  (x :
                                    @Budget.Ok s G B
                                      (@max.{1} (Guard s)
                                        (@SemilatticeSup.toMax.{1} (Guard s)
                                          (@instSemilatticeSupElHFinset.{1} (claims s)))
                                        (@Card.g s G B
                                          (x
                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                          (@Card.into s G B
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i)))))
                                            (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                            (L s)))
                                        (@Card.lock s G B
                                          (x
                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                          (@Card.into s G B
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i)))))
                                            (x_4 i) (R s))
                                          (x_1
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                          (@Card.x s G B
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i)))))
                                            (@Card.into s G B
                                              (x
                                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                        i)))))
                                              (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                              (L s)))))) =>
                                Scale.instLawRWitnessInternalSpaceDyn G)
                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                @pay s G B M
                                  (@max.{1} (Guard s)
                                    (@SemilatticeSup.toMax.{1} (Guard s)
                                      (@instSemilatticeSupElHFinset.{1} (claims s)))
                                    (@Card.g s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (@Card.into s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s)))
                                    (@Card.lock s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (@Card.into s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (x_4 i) (R s))
                                      (x_1
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                      (@Card.x s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (@Card.into s G B
                                          (x
                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                          (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                          (L s))))))
                              (@Plot.app.{2, 0, 2, 1} J_4 (fun (i : Obj.El.{3} (Probe.obj J_4)) => Guard s)
                                (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Guard s) =>
                                  @Budget.Ok s G B x → Scale.R G)
                                (internalSpace.{2} Dyn.{1})
                                (Space.hom.{0, 1} (trivialSpace.{0} Unit)
                                  (Space.witness.{1} (internalSpace.{1} Dyn.{0})))
                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                  instLawElInternalSpaceDyn.{1} (HFinset.{1} (claims s)))
                                (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Guard s) =>
                                  @instLawForallHom.{0, 0, 0, 1} (@Budget.Ok s G B x)
                                    (fun (x : @Budget.Ok s G B x) => Scale.R G) (trivialSpace.{0} Unit)
                                    (Space.witness.{1} (internalSpace.{1} Dyn.{0}))
                                    (instLawTrivialSpaceUnit (@Budget.Ok s G B x))
                                    fun (x : @Budget.Ok s G B x) => Scale.instLawRWitnessInternalSpaceDyn G)
                                (fun (x : Obj.El.{3} (Probe.obj J_4)) => @pay s G B M)
                                (@legal_pay s G B M J_4)
                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                  @max.{1} (Guard s)
                                    (@SemilatticeSup.toMax.{1} (Guard s)
                                      (@instSemilatticeSupElHFinset.{1} (claims s)))
                                    (@Card.g s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (@Card.into s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s)))
                                    (@Card.lock s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (@Card.into s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (x_4 i) (R s))
                                      (x_1
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                      (@Card.x s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (@Card.into s G B
                                          (x
                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                          (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                          (L s)))))
                                (@Transfer.Prog.plot_read.{2, 1} J_4
                                  (@Sigma.{2, 1}
                                    (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Type 1)
                                      fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Type 1) =>
                                      Finset.{1} ρ.2)
                                    fun
                                      (ρ :
                                        @Sigma.{2, 1}
                                          (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Type 1)
                                          fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Type 1) =>
                                          Finset.{1} ρ.2) =>
                                    Finset.{1} ρ.1.2)
                                  (fun
                                      (ρ :
                                        @Sigma.{2, 1}
                                          (@Sigma.{2, 1}
                                            (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Type 1)
                                            fun
                                              (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Type 1) =>
                                            Finset.{1} ρ.2)
                                          fun
                                            (ρ :
                                              @Sigma.{2, 1}
                                                (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Type 1)
                                                fun
                                                  (ρ :
                                                    @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                      Type 1) =>
                                                Finset.{1} ρ.2) =>
                                          Finset.{1} ρ.1.2) =>
                                    Finset.{1} ρ.1.1.2)
                                  (fun
                                      (ρ :
                                        @Sigma.{2, 1}
                                          (@Sigma.{2, 1}
                                            (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Type 1)
                                            fun
                                              (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Type 1) =>
                                            Finset.{1} ρ.2)
                                          fun
                                            (ρ :
                                              @Sigma.{2, 1}
                                                (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Type 1)
                                                fun
                                                  (ρ :
                                                    @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                      Type 1) =>
                                                Finset.{1} ρ.2) =>
                                          Finset.{1} ρ.1.2) =>
                                    @Union.union.{1} (Finset.{1} ρ.1.1.2)
                                      (@Finset.instUnion.{1} ρ.1.1.2 fun (a b : ρ.1.1.2) =>
                                        Classical.propDecidable (@Eq.{2} ρ.1.1.2 a b))
                                      ρ.1.2 ρ.2)
                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                    Transfer.Prog.push.{2, 1}
                                      (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Type 1)
                                        fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Type 1) =>
                                        Finset.{1} ρ.2)
                                      (fun
                                          (ρ :
                                            @Sigma.{2, 1}
                                              (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Type 1)
                                              fun
                                                (ρ :
                                                  @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Type 1) =>
                                              Finset.{1} ρ.2) =>
                                        Finset.{1} ρ.1.2)
                                      (HFinset.{1} (claims s))
                                      (Transfer.Prog.push.{2, 1}
                                        (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Type 1)
                                        (fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Type 1) =>
                                          Finset.{1} ρ.2)
                                        (HFinset.{1} (claims s))
                                        (Transfer.Prog.push.{0, 2} PUnit.{1} (fun (ρ : PUnit.{1}) => Type 1)
                                          (@GermKit.U.standard.{3} (Type 2) (Type 1)) Transfer.Prog.empty
                                          (claims s))
                                        (@Card.g s G B
                                          (x
                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                          (@Card.into s G B
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i)))))
                                            (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                            (L s))))
                                      (@Card.lock s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (@Card.into s G B
                                          (x
                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                          (x_4 i) (R s))
                                        (x_1
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                        (@Card.x s G B
                                          (x
                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                          (@Card.into s G B
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i)))))
                                            (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                            (L s)))))
                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) => HFinset.{1} (claims s))
                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                    @HFinset.instUnionEl._proof_1.{1} (claims s)
                                      (@Card.g s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (@Card.into s G B
                                          (x
                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                          (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                          (L s)))
                                      (@Card.lock s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (@Card.into s G B
                                          (x
                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                          (x_4 i) (R s))
                                        (x_1
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                        (@Card.x s G B
                                          (x
                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                          (@Card.into s G B
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i)))))
                                            (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                            (L s)))))
                                  (@Transfer.Prog.plot_push.{2, 1} J_4
                                    (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Type 1)
                                      fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Type 1) =>
                                      Finset.{1} ρ.2)
                                    (fun
                                        (ρ :
                                          @Sigma.{2, 1}
                                            (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Type 1)
                                            fun
                                              (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Type 1) =>
                                            Finset.{1} ρ.2) =>
                                      Finset.{1} ρ.1.2)
                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) => HFinset.{1} (claims s))
                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                      Transfer.Prog.push.{2, 1}
                                        (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Type 1)
                                        (fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Type 1) =>
                                          Finset.{1} ρ.2)
                                        (HFinset.{1} (claims s))
                                        (Transfer.Prog.push.{0, 2} PUnit.{1} (fun (ρ : PUnit.{1}) => Type 1)
                                          (@GermKit.U.standard.{3} (Type 2) (Type 1)) Transfer.Prog.empty
                                          (claims s))
                                        (@Card.g s G B
                                          (x
                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                          (@Card.into s G B
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i)))))
                                            (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                            (L s))))
                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                      @Card.lock s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (@Card.into s G B
                                          (x
                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                          (x_4 i) (R s))
                                        (x_1
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                        (@Card.x s G B
                                          (x
                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                          (@Card.into s G B
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i)))))
                                            (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                            (L s))))
                                    (@Transfer.Prog.plot_push.{2, 1} J_4
                                      (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Type 1)
                                      (fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Type 1) =>
                                        Finset.{1} ρ.2)
                                      (fun (i : Obj.El.{3} (Probe.obj J_4)) => HFinset.{1} (claims s))
                                      (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                        Transfer.Prog.push.{0, 2} PUnit.{1} (fun (ρ : PUnit.{1}) => Type 1)
                                          (@GermKit.U.standard.{3} (Type 2) (Type 1)) Transfer.Prog.empty
                                          (claims s))
                                      (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                        @Card.g s G B
                                          (x
                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                          (@Card.into s G B
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i)))))
                                            (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                            (L s)))
                                      (@legal_auto.{3, 3}
                                        (Obj.El.{2}
                                          (fixed.{2}
                                            (Option.{2}
                                              (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Type 1))))
                                        (internalSpace.{3} Dyn.{2})
                                        (instLawElInternalSpaceDyn.{2}
                                          (fixed.{2}
                                            (Option.{2}
                                              (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Type 1))))
                                        (instAllLegalEl.{2}
                                          (fixed.{2}
                                            (Option.{2}
                                              (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Type 1))))
                                        (Transfer.Prog.push.{0, 2} PUnit.{1} (fun (ρ : PUnit.{1}) => Type 1)
                                          (@GermKit.U.standard.{3} (Type 2) (Type 1)) Transfer.Prog.empty
                                          (claims s))
                                        J_4)
                                      (@Plot.app.{2, 1, 2, 2} J_4
                                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                          @Card s G B
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i))))))
                                        (fun (i : Obj.El.{3} (Probe.obj J_4))
                                            (x :
                                              @Card s G B
                                                (x
                                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                          i)))))) =>
                                          Guard s)
                                        Card.space (internalSpace.{2} Dyn.{1})
                                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                          @Card.instLawSpace s G B
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i))))))
                                        (fun (i : Obj.El.{3} (Probe.obj J_4))
                                            (x :
                                              @Card s G B
                                                (x
                                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                          i)))))) =>
                                          instLawElInternalSpaceDyn.{1} (HFinset.{1} (claims s)))
                                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                          @Card.g s G B
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i))))))
                                        (@Plot.app.{2, 1, 2, 2} J_4
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) => Target s)
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Target s) =>
                                            @Card s G B x → Guard s)
                                          (internalSpace.{2} Dyn.{1})
                                          (Space.hom.{2, 2} Card.space (internalSpace.{2} Dyn.{1}))
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                            instLawElInternalSpaceDyn.{1} (targets s))
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Target s) =>
                                            @instLawForallHom.{2, 1, 2, 2} (@Card s G B x)
                                              (fun (self : @Card s G B x) => Guard s) Card.space
                                              (internalSpace.{2} Dyn.{1}) (@Card.instLawSpace s G B x)
                                              fun (x : @Card s G B x) =>
                                              instLawElInternalSpaceDyn.{1} (HFinset.{1} (claims s)))
                                          (fun (x : Obj.El.{3} (Probe.obj J_4)) => @Card.g s G B)
                                          (@Card.legal_g s G B J_4)
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                            x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i)))))
                                          (@Plot.app.{4, 1, 4, 2} J_4
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                              Obj.El.{3} (Probe.obj J))
                                            (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                (x : Obj.El.{3} (Probe.obj J)) =>
                                              Target s)
                                            (internalSpace.{4} Dyn.{3}) (internalSpace.{2} Dyn.{1})
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                              instLawElInternalSpaceDyn.{3} (Probe.obj J))
                                            (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                (x : Obj.El.{3} (Probe.obj J)) =>
                                              instLawElInternalSpaceDyn.{1} (targets s))
                                            (fun (x_5 : Obj.El.{3} (Probe.obj J_4)) => x)
                                            (@Plot.asLegal.{1, 2} J
                                              (fun (i : Obj.El.{3} (Probe.obj J)) => Target s)
                                              (internalSpace.{2} Dyn.{1})
                                              (fun (i : Obj.El.{3} (Probe.obj J)) =>
                                                instLawElInternalSpaceDyn.{1} (targets s))
                                              x a J_4)
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                              @ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                            (@Plot.app.{4, 3, 4, 4} J_4
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                Obj.El.{3} (Probe.obj J_1))
                                              (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                  (x : Obj.El.{3} (Probe.obj J_1)) =>
                                                Obj.El.{3} (Probe.obj J))
                                              (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                instLawElInternalSpaceDyn.{3} (Probe.obj J_1))
                                              (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                  (x : Obj.El.{3} (Probe.obj J_1)) =>
                                                instLawElInternalSpaceDyn.{3} (Probe.obj J))
                                              (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                @ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r)
                                              (@legal_ieval_const.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                J_4)
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))
                                              (@Plot.app.{4, 3, 4, 4} J_4
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                  Obj.El.{3} (Probe.obj J_2))
                                                (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                    (x : Obj.El.{3} (Probe.obj J_2)) =>
                                                  Obj.El.{3} (Probe.obj J_1))
                                                (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                  instLawElInternalSpaceDyn.{3} (Probe.obj J_2))
                                                (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                    (x : Obj.El.{3} (Probe.obj J_2)) =>
                                                  instLawElInternalSpaceDyn.{3} (Probe.obj J_1))
                                                (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                  @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1)
                                                (@legal_ieval_const.{3, 3} (Probe.obj J_2) (Probe.obj J_1)
                                                  r_1 J_4)
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                  @ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                                (@Plot.app.{4, 3, 4, 4} J_4
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                    Obj.El.{3} (Probe.obj J_3))
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                      (x : Obj.El.{3} (Probe.obj J_3)) =>
                                                    Obj.El.{3} (Probe.obj J_2))
                                                  (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                    instLawElInternalSpaceDyn.{3} (Probe.obj J_3))
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                      (x : Obj.El.{3} (Probe.obj J_3)) =>
                                                    instLawElInternalSpaceDyn.{3} (Probe.obj J_2))
                                                  (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                    @ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2)
                                                  (@legal_ieval_const.{3, 3} (Probe.obj J_3) (Probe.obj J_2)
                                                    r_2 J_4)
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                    @ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)
                                                  (@Plot.app.{4, 3, 4, 4} J_4
                                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                      Obj.El.{3} (Probe.obj J_4))
                                                    (fun (i x : Obj.El.{3} (Probe.obj J_4)) =>
                                                      Obj.El.{3} (Probe.obj J_3))
                                                    (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                      instLawElInternalSpaceDyn.{3} (Probe.obj J_4))
                                                    (fun (i x : Obj.El.{3} (Probe.obj J_4)) =>
                                                      instLawElInternalSpaceDyn.{3} (Probe.obj J_3))
                                                    (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                      @ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3)
                                                    (@legal_ieval_const.{3, 3} (Probe.obj J_4)
                                                      (Probe.obj J_3) r_3 J_4)
                                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) => i)
                                                    (plot_id J_4)))))))
                                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                          @Card.into s G B
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i)))))
                                            (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                            (L s))
                                        (@Plot.app.{2, 1, 2, 2} J_4
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) => Socket s)
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) (x_5 : Socket s) =>
                                            @Card s G B
                                              (x
                                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                        i))))))
                                          (internalSpace.{2} Dyn.{1}) Card.space
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                            instLawElInternalSpaceDyn.{1} (sockets s))
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) (x_5 : Socket s) =>
                                            @Card.instLawSpace s G B
                                              (x
                                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                        i))))))
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                            @Card.into s G B
                                              (x
                                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                        i)))))
                                              (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))
                                          (@Plot.app.{2, 1, 2, 2} J_4
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                              @Card s G B
                                                (x
                                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                          i))))))
                                            (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                (x_5 :
                                                  @Card s G B
                                                    (x
                                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3)
                                                              r_3 i)))))) =>
                                              Socket s →
                                                @Card s G B
                                                  (x
                                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                            i))))))
                                            Card.space
                                            (Space.hom.{2, 2} (internalSpace.{2} Dyn.{1}) Card.space)
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                              @Card.instLawSpace s G B
                                                (x
                                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                          i))))))
                                            (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                (x_5 :
                                                  @Card s G B
                                                    (x
                                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3)
                                                              r_3 i)))))) =>
                                              @instLawForallHom.{2, 1, 2, 2} (Socket s)
                                                (fun (f : Socket s) =>
                                                  @Card s G B
                                                    (x
                                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3)
                                                              r_3 i))))))
                                                (internalSpace.{2} Dyn.{1}) Card.space
                                                (instLawElInternalSpaceDyn.{1} (sockets s))
                                                fun (x_6 : Socket s) =>
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                    @Card.instLawSpace s G B
                                                      (x
                                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2)
                                                              r_2
                                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3)
                                                                r_3 i))))))
                                                  i)
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                              @Card.into s G B
                                                (x
                                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                          i))))))
                                            (@Plot.app.{2, 1, 2, 2} J_4
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) => Target s)
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Target s) =>
                                                @Card s G B x → Socket s → @Card s G B x)
                                              (internalSpace.{2} Dyn.{1})
                                              (Space.hom.{2, 2} Card.space
                                                (Space.hom.{2, 2} (internalSpace.{2} Dyn.{1}) Card.space))
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                instLawElInternalSpaceDyn.{1} (targets s))
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Target s) =>
                                                @instLawForallHom.{2, 1, 2, 2} (@Card s G B x)
                                                  (fun (E : @Card s G B x) => Socket s → @Card s G B x)
                                                  Card.space
                                                  (Space.hom.{2, 2} (internalSpace.{2} Dyn.{1}) Card.space)
                                                  (@Card.instLawSpace s G B x) fun (x_5 : @Card s G B x) =>
                                                  (fun (x : Target s) =>
                                                      @instLawForallHom.{2, 1, 2, 2} (Socket s)
                                                        (fun (f : Socket s) => @Card s G B x)
                                                        (internalSpace.{2} Dyn.{1}) Card.space
                                                        (instLawElInternalSpaceDyn.{1} (sockets s))
                                                        fun (x_6 : Socket s) => @Card.instLawSpace s G B x)
                                                    x)
                                              (fun (x : Obj.El.{3} (Probe.obj J_4)) => @Card.into s G B)
                                              (@Card.legal_into s G B J_4)
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                x
                                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                          i)))))
                                              (@Plot.app.{4, 1, 4, 2} J_4
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                  Obj.El.{3} (Probe.obj J))
                                                (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                    (x : Obj.El.{3} (Probe.obj J)) =>
                                                  Target s)
                                                (internalSpace.{4} Dyn.{3}) (internalSpace.{2} Dyn.{1})
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                  instLawElInternalSpaceDyn.{3} (Probe.obj J))
                                                (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                    (x : Obj.El.{3} (Probe.obj J)) =>
                                                  instLawElInternalSpaceDyn.{1} (targets s))
                                                (fun (x_5 : Obj.El.{3} (Probe.obj J_4)) => x)
                                                (@Plot.asLegal.{1, 2} J
                                                  (fun (i : Obj.El.{3} (Probe.obj J)) => Target s)
                                                  (internalSpace.{2} Dyn.{1})
                                                  (fun (i : Obj.El.{3} (Probe.obj J)) =>
                                                    instLawElInternalSpaceDyn.{1} (targets s))
                                                  x a J_4)
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                  @ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                          i))))
                                                (@Plot.app.{4, 3, 4, 4} J_4
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                    Obj.El.{3} (Probe.obj J_1))
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                      (x : Obj.El.{3} (Probe.obj J_1)) =>
                                                    Obj.El.{3} (Probe.obj J))
                                                  (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                    instLawElInternalSpaceDyn.{3} (Probe.obj J_1))
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                      (x : Obj.El.{3} (Probe.obj J_1)) =>
                                                    instLawElInternalSpaceDyn.{3} (Probe.obj J))
                                                  (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                    @ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r)
                                                  (@legal_ieval_const.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                    J_4)
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                    @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                          i)))
                                                  (@Plot.app.{4, 3, 4, 4} J_4
                                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                      Obj.El.{3} (Probe.obj J_2))
                                                    (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                        (x : Obj.El.{3} (Probe.obj J_2)) =>
                                                      Obj.El.{3} (Probe.obj J_1))
                                                    (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                      instLawElInternalSpaceDyn.{3} (Probe.obj J_2))
                                                    (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                        (x : Obj.El.{3} (Probe.obj J_2)) =>
                                                      instLawElInternalSpaceDyn.{3} (Probe.obj J_1))
                                                    (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                      @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1)
                                                    (@legal_ieval_const.{3, 3} (Probe.obj J_2)
                                                      (Probe.obj J_1) r_1 J_4)
                                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                      @ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                          i))
                                                    (@Plot.app.{4, 3, 4, 4} J_4
                                                      (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                        Obj.El.{3} (Probe.obj J_3))
                                                      (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                          (x : Obj.El.{3} (Probe.obj J_3)) =>
                                                        Obj.El.{3} (Probe.obj J_2))
                                                      (internalSpace.{4} Dyn.{3})
                                                      (internalSpace.{4} Dyn.{3})
                                                      (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                        instLawElInternalSpaceDyn.{3} (Probe.obj J_3))
                                                      (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                          (x : Obj.El.{3} (Probe.obj J_3)) =>
                                                        instLawElInternalSpaceDyn.{3} (Probe.obj J_2))
                                                      (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                        @ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2)
                                                      (@legal_ieval_const.{3, 3} (Probe.obj J_3)
                                                        (Probe.obj J_2) r_2 J_4)
                                                      (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                        @ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)
                                                      (@Plot.app.{4, 3, 4, 4} J_4
                                                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                          Obj.El.{3} (Probe.obj J_4))
                                                        (fun (i x : Obj.El.{3} (Probe.obj J_4)) =>
                                                          Obj.El.{3} (Probe.obj J_3))
                                                        (internalSpace.{4} Dyn.{3})
                                                        (internalSpace.{4} Dyn.{3})
                                                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                          instLawElInternalSpaceDyn.{3} (Probe.obj J_4))
                                                        (fun (i x : Obj.El.{3} (Probe.obj J_4)) =>
                                                          instLawElInternalSpaceDyn.{3} (Probe.obj J_3))
                                                        (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                          @ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3)
                                                        (@legal_ieval_const.{3, 3} (Probe.obj J_4)
                                                          (Probe.obj J_3) r_3 J_4)
                                                        (fun (i : Obj.El.{3} (Probe.obj J_4)) => i)
                                                        (plot_id J_4)))))))
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                              x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                            (@Plot.app.{4, 1, 4, 2} J_4
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                Obj.El.{3} (Probe.obj J_3))
                                              (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                  (x_5 : Obj.El.{3} (Probe.obj J_3)) =>
                                                @Card s G B
                                                  (x
                                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                          x_5)))))
                                              (internalSpace.{4} Dyn.{3}) Card.space
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                instLawElInternalSpaceDyn.{3} (Probe.obj J_3))
                                              (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                  (x_5 : Obj.El.{3} (Probe.obj J_3)) =>
                                                @Card.instLawSpace s G B
                                                  (x
                                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                          x_5)))))
                                              (fun (x : Obj.El.{3} (Probe.obj J_4)) => x_3)
                                              (@Plot.asLegal.{1, 2} J_3
                                                (fun (i : Obj.El.{3} (Probe.obj J_3)) =>
                                                  @Card s G B
                                                    (x
                                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                            i)))))
                                                Card.space
                                                (fun (i : Obj.El.{3} (Probe.obj J_3)) =>
                                                  @Card.instLawSpace s G B
                                                    (x
                                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                            i)))))
                                                x_3 a_3 J_4)
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                @ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)
                                              (@Plot.app.{4, 3, 4, 4} J_4
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                  Obj.El.{3} (Probe.obj J_4))
                                                (fun (i x : Obj.El.{3} (Probe.obj J_4)) =>
                                                  Obj.El.{3} (Probe.obj J_3))
                                                (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                  instLawElInternalSpaceDyn.{3} (Probe.obj J_4))
                                                (fun (i x : Obj.El.{3} (Probe.obj J_4)) =>
                                                  instLawElInternalSpaceDyn.{3} (Probe.obj J_3))
                                                (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                  @ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3)
                                                (@legal_ieval_const.{3, 3} (Probe.obj J_4) (Probe.obj J_3)
                                                  r_3 J_4)
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) => i) (plot_id J_4))))
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) => L s)
                                          (@legal_auto.{2, 2} (Obj.El.{1} (sockets s))
                                            (internalSpace.{2} Dyn.{1})
                                            (instLawElInternalSpaceDyn.{1} (sockets s))
                                            (instAllLegalEl.{1} (sockets s)) (L s) J_4))))
                                    (@Plot.app.{2, 1, 2, 2} J_4
                                      (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                        @Expr s
                                          (x
                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))))
                                      (fun (i : Obj.El.{3} (Probe.obj J_4))
                                          (x :
                                            @Expr s
                                              (x
                                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                        i)))))) =>
                                        Guard s)
                                      (internalSpace.{2} Dyn.{1}) (internalSpace.{2} Dyn.{1})
                                      (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                        instLawElInternalSpaceDyn.{1}
                                          (@exprs s
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i)))))))
                                      (fun (i : Obj.El.{3} (Probe.obj J_4))
                                          (x :
                                            @Expr s
                                              (x
                                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                        i)))))) =>
                                        instLawElInternalSpaceDyn.{1} (HFinset.{1} (claims s)))
                                      (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                        @Card.lock s G B
                                          (x
                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                          (@Card.into s G B
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i)))))
                                            (x_4 i) (R s))
                                          (x_1
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (@Plot.app.{2, 1, 2, 2} J_4
                                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                          @Sensor s
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i))))))
                                        (fun (i : Obj.El.{3} (Probe.obj J_4))
                                            (x_5 :
                                              @Sensor s
                                                (x
                                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                          i)))))) =>
                                          @Expr s
                                              (x
                                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                        i))))) →
                                            Guard s)
                                        (internalSpace.{2} Dyn.{1})
                                        (Space.hom.{2, 2} (internalSpace.{2} Dyn.{1})
                                          (internalSpace.{2} Dyn.{1}))
                                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                          instLawElInternalSpaceDyn.{1}
                                            (@sensors s
                                              (x
                                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                        i)))))))
                                        (fun (i : Obj.El.{3} (Probe.obj J_4))
                                            (x_5 :
                                              @Sensor s
                                                (x
                                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                          i)))))) =>
                                          @instLawForallHom.{2, 1, 2, 2}
                                            (@Expr s
                                              (x
                                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                        i))))))
                                            (fun
                                                (y :
                                                  @Expr s
                                                    (x
                                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3)
                                                              r_3 i)))))) =>
                                              Guard s)
                                            (internalSpace.{2} Dyn.{1}) (internalSpace.{2} Dyn.{1})
                                            (instLawElInternalSpaceDyn.{1}
                                              (@exprs s
                                                (x
                                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                          i)))))))
                                            fun
                                              (x :
                                                @Expr s
                                                  (x
                                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                            i)))))) =>
                                            instLawElInternalSpaceDyn.{1} (HFinset.{1} (claims s)))
                                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                          @Card.lock s G B
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i)))))
                                            (@Card.into s G B
                                              (x
                                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                        i)))))
                                              (x_4 i) (R s)))
                                        (@Plot.app.{2, 1, 2, 2} J_4
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                            @Card s G B
                                              (x
                                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                        i))))))
                                          (fun (i : Obj.El.{3} (Probe.obj J_4))
                                              (x_5 :
                                                @Card s G B
                                                  (x
                                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                            i)))))) =>
                                            @Sensor s
                                                (x
                                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                          i))))) →
                                              @Expr s
                                                  (x
                                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                            i))))) →
                                                Guard s)
                                          Card.space
                                          (Space.hom.{2, 2} (internalSpace.{2} Dyn.{1})
                                            (Space.hom.{2, 2} (internalSpace.{2} Dyn.{1})
                                              (internalSpace.{2} Dyn.{1})))
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                            @Card.instLawSpace s G B
                                              (x
                                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                        i))))))
                                          (fun (i : Obj.El.{3} (Probe.obj J_4))
                                              (x_5 :
                                                @Card s G B
                                                  (x
                                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                            i)))))) =>
                                            @instLawForallHom.{2, 1, 2, 2}
                                              (@Sensor s
                                                (x
                                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                          i))))))
                                              (fun
                                                  (r_4 :
                                                    @Sensor s
                                                      (x
                                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2)
                                                              r_2
                                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3)
                                                                r_3 i)))))) =>
                                                @Expr s
                                                    (x
                                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3)
                                                              r_3 i))))) →
                                                  Guard s)
                                              (internalSpace.{2} Dyn.{1})
                                              (Space.hom.{2, 2} (internalSpace.{2} Dyn.{1})
                                                (internalSpace.{2} Dyn.{1}))
                                              (instLawElInternalSpaceDyn.{1}
                                                (@sensors s
                                                  (x
                                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                            i)))))))
                                              fun
                                                (x_6 :
                                                  @Sensor s
                                                    (x
                                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3)
                                                              r_3 i)))))) =>
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                  @instLawForallHom.{2, 1, 2, 2}
                                                    (@Expr s
                                                      (x
                                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2)
                                                              r_2
                                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3)
                                                                r_3 i))))))
                                                    (fun
                                                        (y :
                                                          @Expr s
                                                            (x
                                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                                (@ieval.{3, 3} (Probe.obj J_2)
                                                                  (Probe.obj J_1) r_1
                                                                  (@ieval.{3, 3} (Probe.obj J_3)
                                                                    (Probe.obj J_2) r_2
                                                                    (@ieval.{3, 3} (Probe.obj J_4)
                                                                      (Probe.obj J_3) r_3 i)))))) =>
                                                      Guard s)
                                                    (internalSpace.{2} Dyn.{1}) (internalSpace.{2} Dyn.{1})
                                                    (instLawElInternalSpaceDyn.{1}
                                                      (@exprs s
                                                        (x
                                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1)
                                                              r_1
                                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2)
                                                                r_2
                                                                (@ieval.{3, 3} (Probe.obj J_4)
                                                                  (Probe.obj J_3) r_3 i)))))))
                                                    fun
                                                      (x :
                                                        @Expr s
                                                          (x
                                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1)
                                                                r_1
                                                                (@ieval.{3, 3} (Probe.obj J_3)
                                                                  (Probe.obj J_2) r_2
                                                                  (@ieval.{3, 3} (Probe.obj J_4)
                                                                    (Probe.obj J_3) r_3 i)))))) =>
                                                    instLawElInternalSpaceDyn.{1} (HFinset.{1} (claims s)))
                                                i)
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                            @Card.lock s G B
                                              (x
                                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                        i))))))
                                          (@Plot.app.{2, 1, 2, 2} J_4
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) => Target s)
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Target s) =>
                                              @Card s G B x → @Sensor s x → @Expr s x → Guard s)
                                            (internalSpace.{2} Dyn.{1})
                                            (Space.hom.{2, 2} Card.space
                                              (Space.hom.{2, 2} (internalSpace.{2} Dyn.{1})
                                                (Space.hom.{2, 2} (internalSpace.{2} Dyn.{1})
                                                  (internalSpace.{2} Dyn.{1}))))
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                              instLawElInternalSpaceDyn.{1} (targets s))
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Target s) =>
                                              @instLawForallHom.{2, 1, 2, 2} (@Card s G B x)
                                                (fun (E : @Card s G B x) =>
                                                  @Sensor s x → @Expr s x → Guard s)
                                                Card.space
                                                (Space.hom.{2, 2} (internalSpace.{2} Dyn.{1})
                                                  (Space.hom.{2, 2} (internalSpace.{2} Dyn.{1})
                                                    (internalSpace.{2} Dyn.{1})))
                                                (@Card.instLawSpace s G B x) fun (x_5 : @Card s G B x) =>
                                                (fun (x : Target s) =>
                                                    @instLawForallHom.{2, 1, 2, 2} (@Sensor s x)
                                                      (fun (r : @Sensor s x) => @Expr s x → Guard s)
                                                      (internalSpace.{2} Dyn.{1})
                                                      (Space.hom.{2, 2} (internalSpace.{2} Dyn.{1})
                                                        (internalSpace.{2} Dyn.{1}))
                                                      (instLawElInternalSpaceDyn.{1} (@sensors s x))
                                                      fun (x_6 : @Sensor s x) =>
                                                      (fun (x : Target s) =>
                                                          @instLawForallHom.{2, 1, 2, 2} (@Expr s x)
                                                            (fun (y : @Expr s x) => Guard s)
                                                            (internalSpace.{2} Dyn.{1})
                                                            (internalSpace.{2} Dyn.{1})
                                                            (instLawElInternalSpaceDyn.{1} (@exprs s x))
                                                            fun (x : @Expr s x) =>
                                                            instLawElInternalSpaceDyn.{1}
                                                              (HFinset.{1} (claims s)))
                                                        x)
                                                  x)
                                            (fun (x : Obj.El.{3} (Probe.obj J_4)) => @Card.lock s G B)
                                            (@Card.legal_lock s G B J_4)
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                              x
                                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                        i)))))
                                            (@Plot.app.{4, 1, 4, 2} J_4
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                Obj.El.{3} (Probe.obj J))
                                              (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                  (x : Obj.El.{3} (Probe.obj J)) =>
                                                Target s)
                                              (internalSpace.{4} Dyn.{3}) (internalSpace.{2} Dyn.{1})
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                instLawElInternalSpaceDyn.{3} (Probe.obj J))
                                              (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                  (x : Obj.El.{3} (Probe.obj J)) =>
                                                instLawElInternalSpaceDyn.{1} (targets s))
                                              (fun (x_5 : Obj.El.{3} (Probe.obj J_4)) => x)
                                              (@Plot.asLegal.{1, 2} J
                                                (fun (i : Obj.El.{3} (Probe.obj J)) => Target s)
                                                (internalSpace.{2} Dyn.{1})
                                                (fun (i : Obj.El.{3} (Probe.obj J)) =>
                                                  instLawElInternalSpaceDyn.{1} (targets s))
                                                x a J_4)
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                @ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                        i))))
                                              (@Plot.app.{4, 3, 4, 4} J_4
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                  Obj.El.{3} (Probe.obj J_1))
                                                (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                    (x : Obj.El.{3} (Probe.obj J_1)) =>
                                                  Obj.El.{3} (Probe.obj J))
                                                (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                  instLawElInternalSpaceDyn.{3} (Probe.obj J_1))
                                                (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                    (x : Obj.El.{3} (Probe.obj J_1)) =>
                                                  instLawElInternalSpaceDyn.{3} (Probe.obj J))
                                                (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                  @ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r)
                                                (@legal_ieval_const.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                  J_4)
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                  @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                        i)))
                                                (@Plot.app.{4, 3, 4, 4} J_4
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                    Obj.El.{3} (Probe.obj J_2))
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                      (x : Obj.El.{3} (Probe.obj J_2)) =>
                                                    Obj.El.{3} (Probe.obj J_1))
                                                  (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                    instLawElInternalSpaceDyn.{3} (Probe.obj J_2))
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                      (x : Obj.El.{3} (Probe.obj J_2)) =>
                                                    instLawElInternalSpaceDyn.{3} (Probe.obj J_1))
                                                  (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                    @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1)
                                                  (@legal_ieval_const.{3, 3} (Probe.obj J_2) (Probe.obj J_1)
                                                    r_1 J_4)
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                    @ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                                  (@Plot.app.{4, 3, 4, 4} J_4
                                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                      Obj.El.{3} (Probe.obj J_3))
                                                    (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                        (x : Obj.El.{3} (Probe.obj J_3)) =>
                                                      Obj.El.{3} (Probe.obj J_2))
                                                    (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                      instLawElInternalSpaceDyn.{3} (Probe.obj J_3))
                                                    (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                        (x : Obj.El.{3} (Probe.obj J_3)) =>
                                                      instLawElInternalSpaceDyn.{3} (Probe.obj J_2))
                                                    (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                      @ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2)
                                                    (@legal_ieval_const.{3, 3} (Probe.obj J_3)
                                                      (Probe.obj J_2) r_2 J_4)
                                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                      @ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)
                                                    (@Plot.app.{4, 3, 4, 4} J_4
                                                      (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                        Obj.El.{3} (Probe.obj J_4))
                                                      (fun (i x : Obj.El.{3} (Probe.obj J_4)) =>
                                                        Obj.El.{3} (Probe.obj J_3))
                                                      (internalSpace.{4} Dyn.{3})
                                                      (internalSpace.{4} Dyn.{3})
                                                      (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                        instLawElInternalSpaceDyn.{3} (Probe.obj J_4))
                                                      (fun (i x : Obj.El.{3} (Probe.obj J_4)) =>
                                                        instLawElInternalSpaceDyn.{3} (Probe.obj J_3))
                                                      (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                        @ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3)
                                                      (@legal_ieval_const.{3, 3} (Probe.obj J_4)
                                                        (Probe.obj J_3) r_3 J_4)
                                                      (fun (i : Obj.El.{3} (Probe.obj J_4)) => i)
                                                      (plot_id J_4)))))))
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                            @Card.into s G B
                                              (x
                                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                        i)))))
                                              (x_4 i) (R s))
                                          (@Plot.app.{2, 1, 2, 2} J_4
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) => Socket s)
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) (x_5 : Socket s) =>
                                              @Card s G B
                                                (x
                                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                          i))))))
                                            (internalSpace.{2} Dyn.{1}) Card.space
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                              instLawElInternalSpaceDyn.{1} (sockets s))
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) (x_5 : Socket s) =>
                                              @Card.instLawSpace s G B
                                                (x
                                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                          i))))))
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                              @Card.into s G B
                                                (x
                                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                          i)))))
                                                (x_4 i))
                                            (@Plot.app.{2, 1, 2, 2} J_4
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                @Card s G B
                                                  (x
                                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                            i))))))
                                              (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                  (x_5 :
                                                    @Card s G B
                                                      (x
                                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2)
                                                              r_2
                                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3)
                                                                r_3 i)))))) =>
                                                Socket s →
                                                  @Card s G B
                                                    (x
                                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3)
                                                              r_3 i))))))
                                              Card.space
                                              (Space.hom.{2, 2} (internalSpace.{2} Dyn.{1}) Card.space)
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                @Card.instLawSpace s G B
                                                  (x
                                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                            i))))))
                                              (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                  (x_5 :
                                                    @Card s G B
                                                      (x
                                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2)
                                                              r_2
                                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3)
                                                                r_3 i)))))) =>
                                                @instLawForallHom.{2, 1, 2, 2} (Socket s)
                                                  (fun (f : Socket s) =>
                                                    @Card s G B
                                                      (x
                                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2)
                                                              r_2
                                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3)
                                                                r_3 i))))))
                                                  (internalSpace.{2} Dyn.{1}) Card.space
                                                  (instLawElInternalSpaceDyn.{1} (sockets s))
                                                  fun (x_6 : Socket s) =>
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                      @Card.instLawSpace s G B
                                                        (x
                                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1)
                                                              r_1
                                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2)
                                                                r_2
                                                                (@ieval.{3, 3} (Probe.obj J_4)
                                                                  (Probe.obj J_3) r_3 i))))))
                                                    i)
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                @Card.into s G B
                                                  (x
                                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                            i))))))
                                              (@Plot.app.{2, 1, 2, 2} J_4
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) => Target s)
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Target s) =>
                                                  @Card s G B x → Socket s → @Card s G B x)
                                                (internalSpace.{2} Dyn.{1})
                                                (Space.hom.{2, 2} Card.space
                                                  (Space.hom.{2, 2} (internalSpace.{2} Dyn.{1}) Card.space))
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                  instLawElInternalSpaceDyn.{1} (targets s))
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Target s) =>
                                                  @instLawForallHom.{2, 1, 2, 2} (@Card s G B x)
                                                    (fun (E : @Card s G B x) => Socket s → @Card s G B x)
                                                    Card.space
                                                    (Space.hom.{2, 2} (internalSpace.{2} Dyn.{1})
                                                      Card.space)
                                                    (@Card.instLawSpace s G B x)
                                                    fun (x_5 : @Card s G B x) =>
                                                    (fun (x : Target s) =>
                                                        @instLawForallHom.{2, 1, 2, 2} (Socket s)
                                                          (fun (f : Socket s) => @Card s G B x)
                                                          (internalSpace.{2} Dyn.{1}) Card.space
                                                          (instLawElInternalSpaceDyn.{1} (sockets s))
                                                          fun (x_6 : Socket s) =>
                                                          @Card.instLawSpace s G B x)
                                                      x)
                                                (fun (x : Obj.El.{3} (Probe.obj J_4)) => @Card.into s G B)
                                                (@Card.legal_into s G B J_4)
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                  x
                                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                            i)))))
                                                (@Plot.app.{4, 1, 4, 2} J_4
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                    Obj.El.{3} (Probe.obj J))
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                      (x : Obj.El.{3} (Probe.obj J)) =>
                                                    Target s)
                                                  (internalSpace.{4} Dyn.{3}) (internalSpace.{2} Dyn.{1})
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                    instLawElInternalSpaceDyn.{3} (Probe.obj J))
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                      (x : Obj.El.{3} (Probe.obj J)) =>
                                                    instLawElInternalSpaceDyn.{1} (targets s))
                                                  (fun (x_5 : Obj.El.{3} (Probe.obj J_4)) => x)
                                                  (@Plot.asLegal.{1, 2} J
                                                    (fun (i : Obj.El.{3} (Probe.obj J)) => Target s)
                                                    (internalSpace.{2} Dyn.{1})
                                                    (fun (i : Obj.El.{3} (Probe.obj J)) =>
                                                      instLawElInternalSpaceDyn.{1} (targets s))
                                                    x a J_4)
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                    @ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                            i))))
                                                  (@Plot.app.{4, 3, 4, 4} J_4
                                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                      Obj.El.{3} (Probe.obj J_1))
                                                    (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                        (x : Obj.El.{3} (Probe.obj J_1)) =>
                                                      Obj.El.{3} (Probe.obj J))
                                                    (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                      instLawElInternalSpaceDyn.{3} (Probe.obj J_1))
                                                    (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                        (x : Obj.El.{3} (Probe.obj J_1)) =>
                                                      instLawElInternalSpaceDyn.{3} (Probe.obj J))
                                                    (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                      @ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r)
                                                    (@legal_ieval_const.{3, 3} (Probe.obj J_1) (Probe.obj J)
                                                      r J_4)
                                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                      @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                            i)))
                                                    (@Plot.app.{4, 3, 4, 4} J_4
                                                      (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                        Obj.El.{3} (Probe.obj J_2))
                                                      (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                          (x : Obj.El.{3} (Probe.obj J_2)) =>
                                                        Obj.El.{3} (Probe.obj J_1))
                                                      (internalSpace.{4} Dyn.{3})
                                                      (internalSpace.{4} Dyn.{3})
                                                      (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                        instLawElInternalSpaceDyn.{3} (Probe.obj J_2))
                                                      (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                          (x : Obj.El.{3} (Probe.obj J_2)) =>
                                                        instLawElInternalSpaceDyn.{3} (Probe.obj J_1))
                                                      (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                        @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1)
                                                      (@legal_ieval_const.{3, 3} (Probe.obj J_2)
                                                        (Probe.obj J_1) r_1 J_4)
                                                      (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                        @ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                            i))
                                                      (@Plot.app.{4, 3, 4, 4} J_4
                                                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                          Obj.El.{3} (Probe.obj J_3))
                                                        (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                            (x : Obj.El.{3} (Probe.obj J_3)) =>
                                                          Obj.El.{3} (Probe.obj J_2))
                                                        (internalSpace.{4} Dyn.{3})
                                                        (internalSpace.{4} Dyn.{3})
                                                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                          instLawElInternalSpaceDyn.{3} (Probe.obj J_3))
                                                        (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                            (x : Obj.El.{3} (Probe.obj J_3)) =>
                                                          instLawElInternalSpaceDyn.{3} (Probe.obj J_2))
                                                        (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                          @ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2)
                                                        (@legal_ieval_const.{3, 3} (Probe.obj J_3)
                                                          (Probe.obj J_2) r_2 J_4)
                                                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                          @ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                            i)
                                                        (@Plot.app.{4, 3, 4, 4} J_4
                                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                            Obj.El.{3} (Probe.obj J_4))
                                                          (fun (i x : Obj.El.{3} (Probe.obj J_4)) =>
                                                            Obj.El.{3} (Probe.obj J_3))
                                                          (internalSpace.{4} Dyn.{3})
                                                          (internalSpace.{4} Dyn.{3})
                                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                            instLawElInternalSpaceDyn.{3} (Probe.obj J_4))
                                                          (fun (i x : Obj.El.{3} (Probe.obj J_4)) =>
                                                            instLawElInternalSpaceDyn.{3} (Probe.obj J_3))
                                                          (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                            @ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3)
                                                              r_3)
                                                          (@legal_ieval_const.{3, 3} (Probe.obj J_4)
                                                            (Probe.obj J_3) r_3 J_4)
                                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) => i)
                                                          (plot_id J_4)))))))
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) => x_4 i) a_4)
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) => R s)
                                            (@legal_auto.{2, 2} (Obj.El.{1} (sockets s))
                                              (internalSpace.{2} Dyn.{1})
                                              (instLawElInternalSpaceDyn.{1} (sockets s))
                                              (instAllLegalEl.{1} (sockets s)) (R s) J_4)))
                                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                          x_1
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                        (@Plot.app.{4, 1, 4, 2} J_4
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                            Obj.El.{3} (Probe.obj J_1))
                                          (fun (i : Obj.El.{3} (Probe.obj J_4))
                                              (x_5 : Obj.El.{3} (Probe.obj J_1)) =>
                                            @Sensor s
                                              (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r x_5)))
                                          (internalSpace.{4} Dyn.{3}) (internalSpace.{2} Dyn.{1})
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                            instLawElInternalSpaceDyn.{3} (Probe.obj J_1))
                                          (fun (i : Obj.El.{3} (Probe.obj J_4))
                                              (x_5 : Obj.El.{3} (Probe.obj J_1)) =>
                                            instLawElInternalSpaceDyn.{1}
                                              (@sensors s
                                                (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r x_5))))
                                          (fun (x : Obj.El.{3} (Probe.obj J_4)) => x_1)
                                          (@Plot.asLegal.{1, 2} J_1
                                            (fun (i : Obj.El.{3} (Probe.obj J_1)) =>
                                              @Sensor s
                                                (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)))
                                            (internalSpace.{2} Dyn.{1})
                                            (fun (i : Obj.El.{3} (Probe.obj J_1)) =>
                                              instLawElInternalSpaceDyn.{1}
                                                (@sensors s
                                                  (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i))))
                                            x_1 a_1 J_4)
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                            @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))
                                          (@Plot.app.{4, 3, 4, 4} J_4
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                              Obj.El.{3} (Probe.obj J_2))
                                            (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                (x : Obj.El.{3} (Probe.obj J_2)) =>
                                              Obj.El.{3} (Probe.obj J_1))
                                            (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                              instLawElInternalSpaceDyn.{3} (Probe.obj J_2))
                                            (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                (x : Obj.El.{3} (Probe.obj J_2)) =>
                                              instLawElInternalSpaceDyn.{3} (Probe.obj J_1))
                                            (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                              @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1)
                                            (@legal_ieval_const.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              J_4)
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                              @ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                            (@Plot.app.{4, 3, 4, 4} J_4
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                Obj.El.{3} (Probe.obj J_3))
                                              (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                  (x : Obj.El.{3} (Probe.obj J_3)) =>
                                                Obj.El.{3} (Probe.obj J_2))
                                              (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                instLawElInternalSpaceDyn.{3} (Probe.obj J_3))
                                              (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                  (x : Obj.El.{3} (Probe.obj J_3)) =>
                                                instLawElInternalSpaceDyn.{3} (Probe.obj J_2))
                                              (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                @ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2)
                                              (@legal_ieval_const.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                J_4)
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                @ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)
                                              (@Plot.app.{4, 3, 4, 4} J_4
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                  Obj.El.{3} (Probe.obj J_4))
                                                (fun (i x : Obj.El.{3} (Probe.obj J_4)) =>
                                                  Obj.El.{3} (Probe.obj J_3))
                                                (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                  instLawElInternalSpaceDyn.{3} (Probe.obj J_4))
                                                (fun (i x : Obj.El.{3} (Probe.obj J_4)) =>
                                                  instLawElInternalSpaceDyn.{3} (Probe.obj J_3))
                                                (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                  @ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3)
                                                (@legal_ieval_const.{3, 3} (Probe.obj J_4) (Probe.obj J_3)
                                                  r_3 J_4)
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) => i)
                                                (plot_id J_4))))))
                                      (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                        @Card.x s G B
                                          (x
                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                          (@Card.into s G B
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i)))))
                                            (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                            (L s)))
                                      (@Plot.app.{2, 1, 2, 2} J_4
                                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                          @Card s G B
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i))))))
                                        (fun (i : Obj.El.{3} (Probe.obj J_4))
                                            (x_5 :
                                              @Card s G B
                                                (x
                                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                          i)))))) =>
                                          @Expr s
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i))))))
                                        Card.space (internalSpace.{2} Dyn.{1})
                                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                          @Card.instLawSpace s G B
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i))))))
                                        (fun (i : Obj.El.{3} (Probe.obj J_4))
                                            (x_5 :
                                              @Card s G B
                                                (x
                                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                          i)))))) =>
                                          instLawElInternalSpaceDyn.{1}
                                            (@exprs s
                                              (x
                                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                        i)))))))
                                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                          @Card.x s G B
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i))))))
                                        (@Plot.app.{2, 1, 2, 2} J_4
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) => Target s)
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Target s) =>
                                            @Card s G B x → @Expr s x)
                                          (internalSpace.{2} Dyn.{1})
                                          (Space.hom.{2, 2} Card.space (internalSpace.{2} Dyn.{1}))
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                            instLawElInternalSpaceDyn.{1} (targets s))
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Target s) =>
                                            @instLawForallHom.{2, 1, 2, 2} (@Card s G B x)
                                              (fun (self : @Card s G B x) => @Expr s x) Card.space
                                              (internalSpace.{2} Dyn.{1}) (@Card.instLawSpace s G B x)
                                              fun (x_5 : @Card s G B x) =>
                                              (fun (x : Target s) =>
                                                  instLawElInternalSpaceDyn.{1} (@exprs s x))
                                                x)
                                          (fun (x : Obj.El.{3} (Probe.obj J_4)) => @Card.x s G B)
                                          (@Card.legal_x s G B J_4)
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                            x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i)))))
                                          (@Plot.app.{4, 1, 4, 2} J_4
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                              Obj.El.{3} (Probe.obj J))
                                            (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                (x : Obj.El.{3} (Probe.obj J)) =>
                                              Target s)
                                            (internalSpace.{4} Dyn.{3}) (internalSpace.{2} Dyn.{1})
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                              instLawElInternalSpaceDyn.{3} (Probe.obj J))
                                            (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                (x : Obj.El.{3} (Probe.obj J)) =>
                                              instLawElInternalSpaceDyn.{1} (targets s))
                                            (fun (x_5 : Obj.El.{3} (Probe.obj J_4)) => x)
                                            (@Plot.asLegal.{1, 2} J
                                              (fun (i : Obj.El.{3} (Probe.obj J)) => Target s)
                                              (internalSpace.{2} Dyn.{1})
                                              (fun (i : Obj.El.{3} (Probe.obj J)) =>
                                                instLawElInternalSpaceDyn.{1} (targets s))
                                              x a J_4)
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                              @ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                            (@Plot.app.{4, 3, 4, 4} J_4
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                Obj.El.{3} (Probe.obj J_1))
                                              (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                  (x : Obj.El.{3} (Probe.obj J_1)) =>
                                                Obj.El.{3} (Probe.obj J))
                                              (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                instLawElInternalSpaceDyn.{3} (Probe.obj J_1))
                                              (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                  (x : Obj.El.{3} (Probe.obj J_1)) =>
                                                instLawElInternalSpaceDyn.{3} (Probe.obj J))
                                              (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                @ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r)
                                              (@legal_ieval_const.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                J_4)
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))
                                              (@Plot.app.{4, 3, 4, 4} J_4
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                  Obj.El.{3} (Probe.obj J_2))
                                                (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                    (x : Obj.El.{3} (Probe.obj J_2)) =>
                                                  Obj.El.{3} (Probe.obj J_1))
                                                (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                  instLawElInternalSpaceDyn.{3} (Probe.obj J_2))
                                                (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                    (x : Obj.El.{3} (Probe.obj J_2)) =>
                                                  instLawElInternalSpaceDyn.{3} (Probe.obj J_1))
                                                (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                  @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1)
                                                (@legal_ieval_const.{3, 3} (Probe.obj J_2) (Probe.obj J_1)
                                                  r_1 J_4)
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                  @ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                                (@Plot.app.{4, 3, 4, 4} J_4
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                    Obj.El.{3} (Probe.obj J_3))
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                      (x : Obj.El.{3} (Probe.obj J_3)) =>
                                                    Obj.El.{3} (Probe.obj J_2))
                                                  (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                    instLawElInternalSpaceDyn.{3} (Probe.obj J_3))
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                      (x : Obj.El.{3} (Probe.obj J_3)) =>
                                                    instLawElInternalSpaceDyn.{3} (Probe.obj J_2))
                                                  (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                    @ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2)
                                                  (@legal_ieval_const.{3, 3} (Probe.obj J_3) (Probe.obj J_2)
                                                    r_2 J_4)
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                    @ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)
                                                  (@Plot.app.{4, 3, 4, 4} J_4
                                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                      Obj.El.{3} (Probe.obj J_4))
                                                    (fun (i x : Obj.El.{3} (Probe.obj J_4)) =>
                                                      Obj.El.{3} (Probe.obj J_3))
                                                    (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                      instLawElInternalSpaceDyn.{3} (Probe.obj J_4))
                                                    (fun (i x : Obj.El.{3} (Probe.obj J_4)) =>
                                                      instLawElInternalSpaceDyn.{3} (Probe.obj J_3))
                                                    (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                      @ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3)
                                                    (@legal_ieval_const.{3, 3} (Probe.obj J_4)
                                                      (Probe.obj J_3) r_3 J_4)
                                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) => i)
                                                    (plot_id J_4)))))))
                                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                          @Card.into s G B
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i)))))
                                            (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                            (L s))
                                        (@Plot.app.{2, 1, 2, 2} J_4
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) => Socket s)
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) (x_5 : Socket s) =>
                                            @Card s G B
                                              (x
                                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                        i))))))
                                          (internalSpace.{2} Dyn.{1}) Card.space
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                            instLawElInternalSpaceDyn.{1} (sockets s))
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) (x_5 : Socket s) =>
                                            @Card.instLawSpace s G B
                                              (x
                                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                        i))))))
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                            @Card.into s G B
                                              (x
                                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                        i)))))
                                              (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))
                                          (@Plot.app.{2, 1, 2, 2} J_4
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                              @Card s G B
                                                (x
                                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                          i))))))
                                            (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                (x_5 :
                                                  @Card s G B
                                                    (x
                                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3)
                                                              r_3 i)))))) =>
                                              Socket s →
                                                @Card s G B
                                                  (x
                                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                            i))))))
                                            Card.space
                                            (Space.hom.{2, 2} (internalSpace.{2} Dyn.{1}) Card.space)
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                              @Card.instLawSpace s G B
                                                (x
                                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                          i))))))
                                            (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                (x_5 :
                                                  @Card s G B
                                                    (x
                                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3)
                                                              r_3 i)))))) =>
                                              @instLawForallHom.{2, 1, 2, 2} (Socket s)
                                                (fun (f : Socket s) =>
                                                  @Card s G B
                                                    (x
                                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3)
                                                              r_3 i))))))
                                                (internalSpace.{2} Dyn.{1}) Card.space
                                                (instLawElInternalSpaceDyn.{1} (sockets s))
                                                fun (x_6 : Socket s) =>
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                    @Card.instLawSpace s G B
                                                      (x
                                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2)
                                                              r_2
                                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3)
                                                                r_3 i))))))
                                                  i)
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                              @Card.into s G B
                                                (x
                                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                          i))))))
                                            (@Plot.app.{2, 1, 2, 2} J_4
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) => Target s)
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Target s) =>
                                                @Card s G B x → Socket s → @Card s G B x)
                                              (internalSpace.{2} Dyn.{1})
                                              (Space.hom.{2, 2} Card.space
                                                (Space.hom.{2, 2} (internalSpace.{2} Dyn.{1}) Card.space))
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                instLawElInternalSpaceDyn.{1} (targets s))
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Target s) =>
                                                @instLawForallHom.{2, 1, 2, 2} (@Card s G B x)
                                                  (fun (E : @Card s G B x) => Socket s → @Card s G B x)
                                                  Card.space
                                                  (Space.hom.{2, 2} (internalSpace.{2} Dyn.{1}) Card.space)
                                                  (@Card.instLawSpace s G B x) fun (x_5 : @Card s G B x) =>
                                                  (fun (x : Target s) =>
                                                      @instLawForallHom.{2, 1, 2, 2} (Socket s)
                                                        (fun (f : Socket s) => @Card s G B x)
                                                        (internalSpace.{2} Dyn.{1}) Card.space
                                                        (instLawElInternalSpaceDyn.{1} (sockets s))
                                                        fun (x_6 : Socket s) => @Card.instLawSpace s G B x)
                                                    x)
                                              (fun (x : Obj.El.{3} (Probe.obj J_4)) => @Card.into s G B)
                                              (@Card.legal_into s G B J_4)
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                x
                                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                          i)))))
                                              (@Plot.app.{4, 1, 4, 2} J_4
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                  Obj.El.{3} (Probe.obj J))
                                                (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                    (x : Obj.El.{3} (Probe.obj J)) =>
                                                  Target s)
                                                (internalSpace.{4} Dyn.{3}) (internalSpace.{2} Dyn.{1})
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                  instLawElInternalSpaceDyn.{3} (Probe.obj J))
                                                (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                    (x : Obj.El.{3} (Probe.obj J)) =>
                                                  instLawElInternalSpaceDyn.{1} (targets s))
                                                (fun (x_5 : Obj.El.{3} (Probe.obj J_4)) => x)
                                                (@Plot.asLegal.{1, 2} J
                                                  (fun (i : Obj.El.{3} (Probe.obj J)) => Target s)
                                                  (internalSpace.{2} Dyn.{1})
                                                  (fun (i : Obj.El.{3} (Probe.obj J)) =>
                                                    instLawElInternalSpaceDyn.{1} (targets s))
                                                  x a J_4)
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                  @ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                          i))))
                                                (@Plot.app.{4, 3, 4, 4} J_4
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                    Obj.El.{3} (Probe.obj J_1))
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                      (x : Obj.El.{3} (Probe.obj J_1)) =>
                                                    Obj.El.{3} (Probe.obj J))
                                                  (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                    instLawElInternalSpaceDyn.{3} (Probe.obj J_1))
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                      (x : Obj.El.{3} (Probe.obj J_1)) =>
                                                    instLawElInternalSpaceDyn.{3} (Probe.obj J))
                                                  (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                    @ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r)
                                                  (@legal_ieval_const.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                    J_4)
                                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                    @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                          i)))
                                                  (@Plot.app.{4, 3, 4, 4} J_4
                                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                      Obj.El.{3} (Probe.obj J_2))
                                                    (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                        (x : Obj.El.{3} (Probe.obj J_2)) =>
                                                      Obj.El.{3} (Probe.obj J_1))
                                                    (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                      instLawElInternalSpaceDyn.{3} (Probe.obj J_2))
                                                    (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                        (x : Obj.El.{3} (Probe.obj J_2)) =>
                                                      instLawElInternalSpaceDyn.{3} (Probe.obj J_1))
                                                    (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                      @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1)
                                                    (@legal_ieval_const.{3, 3} (Probe.obj J_2)
                                                      (Probe.obj J_1) r_1 J_4)
                                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                      @ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                          i))
                                                    (@Plot.app.{4, 3, 4, 4} J_4
                                                      (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                        Obj.El.{3} (Probe.obj J_3))
                                                      (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                          (x : Obj.El.{3} (Probe.obj J_3)) =>
                                                        Obj.El.{3} (Probe.obj J_2))
                                                      (internalSpace.{4} Dyn.{3})
                                                      (internalSpace.{4} Dyn.{3})
                                                      (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                        instLawElInternalSpaceDyn.{3} (Probe.obj J_3))
                                                      (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                          (x : Obj.El.{3} (Probe.obj J_3)) =>
                                                        instLawElInternalSpaceDyn.{3} (Probe.obj J_2))
                                                      (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                        @ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2)
                                                      (@legal_ieval_const.{3, 3} (Probe.obj J_3)
                                                        (Probe.obj J_2) r_2 J_4)
                                                      (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                        @ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)
                                                      (@Plot.app.{4, 3, 4, 4} J_4
                                                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                          Obj.El.{3} (Probe.obj J_4))
                                                        (fun (i x : Obj.El.{3} (Probe.obj J_4)) =>
                                                          Obj.El.{3} (Probe.obj J_3))
                                                        (internalSpace.{4} Dyn.{3})
                                                        (internalSpace.{4} Dyn.{3})
                                                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                          instLawElInternalSpaceDyn.{3} (Probe.obj J_4))
                                                        (fun (i x : Obj.El.{3} (Probe.obj J_4)) =>
                                                          instLawElInternalSpaceDyn.{3} (Probe.obj J_3))
                                                        (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                          @ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3)
                                                        (@legal_ieval_const.{3, 3} (Probe.obj J_4)
                                                          (Probe.obj J_3) r_3 J_4)
                                                        (fun (i : Obj.El.{3} (Probe.obj J_4)) => i)
                                                        (plot_id J_4)))))))
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                              x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                            (@Plot.app.{4, 1, 4, 2} J_4
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                Obj.El.{3} (Probe.obj J_3))
                                              (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                  (x_5 : Obj.El.{3} (Probe.obj J_3)) =>
                                                @Card s G B
                                                  (x
                                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                          x_5)))))
                                              (internalSpace.{4} Dyn.{3}) Card.space
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                instLawElInternalSpaceDyn.{3} (Probe.obj J_3))
                                              (fun (i : Obj.El.{3} (Probe.obj J_4))
                                                  (x_5 : Obj.El.{3} (Probe.obj J_3)) =>
                                                @Card.instLawSpace s G B
                                                  (x
                                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                          x_5)))))
                                              (fun (x : Obj.El.{3} (Probe.obj J_4)) => x_3)
                                              (@Plot.asLegal.{1, 2} J_3
                                                (fun (i : Obj.El.{3} (Probe.obj J_3)) =>
                                                  @Card s G B
                                                    (x
                                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                            i)))))
                                                Card.space
                                                (fun (i : Obj.El.{3} (Probe.obj J_3)) =>
                                                  @Card.instLawSpace s G B
                                                    (x
                                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                            i)))))
                                                x_3 a_3 J_4)
                                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                @ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)
                                              (@Plot.app.{4, 3, 4, 4} J_4
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                  Obj.El.{3} (Probe.obj J_4))
                                                (fun (i x : Obj.El.{3} (Probe.obj J_4)) =>
                                                  Obj.El.{3} (Probe.obj J_3))
                                                (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                                  instLawElInternalSpaceDyn.{3} (Probe.obj J_4))
                                                (fun (i x : Obj.El.{3} (Probe.obj J_4)) =>
                                                  instLawElInternalSpaceDyn.{3} (Probe.obj J_3))
                                                (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                                  @ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3)
                                                (@legal_ieval_const.{3, 3} (Probe.obj J_4) (Probe.obj J_3)
                                                  r_3 J_4)
                                                (fun (i : Obj.El.{3} (Probe.obj J_4)) => i) (plot_id J_4))))
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) => L s)
                                          (@legal_auto.{2, 2} (Obj.El.{1} (sockets s))
                                            (internalSpace.{2} Dyn.{1})
                                            (instLawElInternalSpaceDyn.{1} (sockets s))
                                            (instAllLegalEl.{1} (sockets s)) (L s) J_4)))))))
                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                @Budget.Ok.sup s G B
                                  (@Card.g s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s)))
                                  (@Card.lock s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_4 i) (R s))
                                    (x_1
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                    (@Card.x s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (@Card.into s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s))))
                                  (@Card.ok s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s)))
                                  (@Card.ok_lock s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_4 i) (R s))
                                    (x_1
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                    (x_2
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))
                                    (@Card.x s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (@Card.into s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s)))
                                    (@Card.good s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (@Card.into s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                        (L s)))))
                              (@plot_proof J_4
                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                  @Budget.Ok s G B
                                    (@max.{1} (Guard s)
                                      (@SemilatticeSup.toMax.{1} (Guard s)
                                        (@instSemilatticeSupElHFinset.{1} (claims s)))
                                      (@Card.g s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (@Card.into s G B
                                          (x
                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                          (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                          (L s)))
                                      (@Card.lock s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (@Card.into s G B
                                          (x
                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                          (x_4 i) (R s))
                                        (x_1
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                        (@Card.x s G B
                                          (x
                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                          (@Card.into s G B
                                            (x
                                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                      i)))))
                                            (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                            (L s))))))
                                fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                @Budget.Ok.sup s G B
                                  (@Card.g s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s)))
                                  (@Card.lock s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_4 i) (R s))
                                    (x_1
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                    (@Card.x s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (@Card.into s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s))))
                                  (@Card.ok s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s)))
                                  (@Card.ok_lock s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (@Card.into s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_4 i) (R s))
                                    (x_1
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                    (x_2
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))
                                    (@Card.x s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (@Card.into s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)) (L s)))
                                    (@Card.good s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (@Card.into s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                        (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                        (L s)))))))
                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                            @pay s G B M
                              (@Card.g s G B
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))
                              (@Card.ok s G B
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                          (@Plot.app.{0, 0, 0, 1} J_4
                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                              @Budget.Ok s G B
                                (@Card.g s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                  (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                            (fun (i : Obj.El.{3} (Probe.obj J_4))
                                (x :
                                  @Budget.Ok s G B
                                    (@Card.g s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))) =>
                              Scale.R G)
                            (trivialSpace.{0} Unit) (Space.witness.{1} (internalSpace.{1} Dyn.{0}))
                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                              instLawTrivialSpaceUnit
                                (@Budget.Ok s G B
                                  (@Card.g s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                            (fun (i : Obj.El.{3} (Probe.obj J_4))
                                (x :
                                  @Budget.Ok s G B
                                    (@Card.g s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                      (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))) =>
                              Scale.instLawRWitnessInternalSpaceDyn G)
                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                              @pay s G B M
                                (@Card.g s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                  (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                            (@Plot.app.{2, 0, 2, 1} J_4 (fun (i : Obj.El.{3} (Probe.obj J_4)) => Guard s)
                              (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Guard s) =>
                                @Budget.Ok s G B x → Scale.R G)
                              (internalSpace.{2} Dyn.{1})
                              (Space.hom.{0, 1} (trivialSpace.{0} Unit)
                                (Space.witness.{1} (internalSpace.{1} Dyn.{0})))
                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                instLawElInternalSpaceDyn.{1} (HFinset.{1} (claims s)))
                              (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Guard s) =>
                                @instLawForallHom.{0, 0, 0, 1} (@Budget.Ok s G B x)
                                  (fun (x : @Budget.Ok s G B x) => Scale.R G) (trivialSpace.{0} Unit)
                                  (Space.witness.{1} (internalSpace.{1} Dyn.{0}))
                                  (instLawTrivialSpaceUnit (@Budget.Ok s G B x))
                                  fun (x : @Budget.Ok s G B x) => Scale.instLawRWitnessInternalSpaceDyn G)
                              (fun (x : Obj.El.{3} (Probe.obj J_4)) => @pay s G B M)
                              (@legal_pay s G B M J_4)
                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                @Card.g s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                  (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))
                              (@Plot.app.{2, 1, 2, 2} J_4
                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                  @Card s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))))
                                (fun (i : Obj.El.{3} (Probe.obj J_4))
                                    (x :
                                      @Card s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                  i)))))) =>
                                  Guard s)
                                Card.space (internalSpace.{2} Dyn.{1})
                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                  @Card.instLawSpace s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))))
                                (fun (i : Obj.El.{3} (Probe.obj J_4))
                                    (x :
                                      @Card s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                  i)))))) =>
                                  instLawElInternalSpaceDyn.{1} (HFinset.{1} (claims s)))
                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                  @Card.g s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))))
                                (@Plot.app.{2, 1, 2, 2} J_4
                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) => Target s)
                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Target s) =>
                                    @Card s G B x → Guard s)
                                  (internalSpace.{2} Dyn.{1})
                                  (Space.hom.{2, 2} Card.space (internalSpace.{2} Dyn.{1}))
                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                    instLawElInternalSpaceDyn.{1} (targets s))
                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Target s) =>
                                    @instLawForallHom.{2, 1, 2, 2} (@Card s G B x)
                                      (fun (self : @Card s G B x) => Guard s) Card.space
                                      (internalSpace.{2} Dyn.{1}) (@Card.instLawSpace s G B x)
                                      fun (x : @Card s G B x) =>
                                      instLawElInternalSpaceDyn.{1} (HFinset.{1} (claims s)))
                                  (fun (x : Obj.El.{3} (Probe.obj J_4)) => @Card.g s G B)
                                  (@Card.legal_g s G B J_4)
                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                    x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                  (@Plot.app.{4, 1, 4, 2} J_4
                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) => Obj.El.{3} (Probe.obj J))
                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Obj.El.{3} (Probe.obj J)) =>
                                      Target s)
                                    (internalSpace.{4} Dyn.{3}) (internalSpace.{2} Dyn.{1})
                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                      instLawElInternalSpaceDyn.{3} (Probe.obj J))
                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Obj.El.{3} (Probe.obj J)) =>
                                      instLawElInternalSpaceDyn.{1} (targets s))
                                    (fun (x_5 : Obj.El.{3} (Probe.obj J_4)) => x)
                                    (@Plot.asLegal.{1, 2} J (fun (i : Obj.El.{3} (Probe.obj J)) => Target s)
                                      (internalSpace.{2} Dyn.{1})
                                      (fun (i : Obj.El.{3} (Probe.obj J)) =>
                                        instLawElInternalSpaceDyn.{1} (targets s))
                                      x a J_4)
                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                      @ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                    (@Plot.app.{4, 3, 4, 4} J_4
                                      (fun (i : Obj.El.{3} (Probe.obj J_4)) => Obj.El.{3} (Probe.obj J_1))
                                      (fun (i : Obj.El.{3} (Probe.obj J_4))
                                          (x : Obj.El.{3} (Probe.obj J_1)) =>
                                        Obj.El.{3} (Probe.obj J))
                                      (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                      (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                        instLawElInternalSpaceDyn.{3} (Probe.obj J_1))
                                      (fun (i : Obj.El.{3} (Probe.obj J_4))
                                          (x : Obj.El.{3} (Probe.obj J_1)) =>
                                        instLawElInternalSpaceDyn.{3} (Probe.obj J))
                                      (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                        @ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r)
                                      (@legal_ieval_const.{3, 3} (Probe.obj J_1) (Probe.obj J) r J_4)
                                      (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                        @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))
                                      (@Plot.app.{4, 3, 4, 4} J_4
                                        (fun (i : Obj.El.{3} (Probe.obj J_4)) => Obj.El.{3} (Probe.obj J_2))
                                        (fun (i : Obj.El.{3} (Probe.obj J_4))
                                            (x : Obj.El.{3} (Probe.obj J_2)) =>
                                          Obj.El.{3} (Probe.obj J_1))
                                        (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                          instLawElInternalSpaceDyn.{3} (Probe.obj J_2))
                                        (fun (i : Obj.El.{3} (Probe.obj J_4))
                                            (x : Obj.El.{3} (Probe.obj J_2)) =>
                                          instLawElInternalSpaceDyn.{3} (Probe.obj J_1))
                                        (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                          @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1)
                                        (@legal_ieval_const.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 J_4)
                                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                          @ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                        (@Plot.app.{4, 3, 4, 4} J_4
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                            Obj.El.{3} (Probe.obj J_3))
                                          (fun (i : Obj.El.{3} (Probe.obj J_4))
                                              (x : Obj.El.{3} (Probe.obj J_3)) =>
                                            Obj.El.{3} (Probe.obj J_2))
                                          (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                            instLawElInternalSpaceDyn.{3} (Probe.obj J_3))
                                          (fun (i : Obj.El.{3} (Probe.obj J_4))
                                              (x : Obj.El.{3} (Probe.obj J_3)) =>
                                            instLawElInternalSpaceDyn.{3} (Probe.obj J_2))
                                          (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                            @ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2)
                                          (@legal_ieval_const.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            J_4)
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                            @ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)
                                          (@Plot.app.{4, 3, 4, 4} J_4
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                              Obj.El.{3} (Probe.obj J_4))
                                            (fun (i x : Obj.El.{3} (Probe.obj J_4)) =>
                                              Obj.El.{3} (Probe.obj J_3))
                                            (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                              instLawElInternalSpaceDyn.{3} (Probe.obj J_4))
                                            (fun (i x : Obj.El.{3} (Probe.obj J_4)) =>
                                              instLawElInternalSpaceDyn.{3} (Probe.obj J_3))
                                            (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                              @ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3)
                                            (@legal_ieval_const.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                              J_4)
                                            (fun (i : Obj.El.{3} (Probe.obj J_4)) => i) (plot_id J_4)))))))
                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                  x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                (@Plot.app.{4, 1, 4, 2} J_4
                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) => Obj.El.{3} (Probe.obj J_3))
                                  (fun (i : Obj.El.{3} (Probe.obj J_4))
                                      (x_5 : Obj.El.{3} (Probe.obj J_3)) =>
                                    @Card s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 x_5)))))
                                  (internalSpace.{4} Dyn.{3}) Card.space
                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                    instLawElInternalSpaceDyn.{3} (Probe.obj J_3))
                                  (fun (i : Obj.El.{3} (Probe.obj J_4))
                                      (x_5 : Obj.El.{3} (Probe.obj J_3)) =>
                                    @Card.instLawSpace s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 x_5)))))
                                  (fun (x : Obj.El.{3} (Probe.obj J_4)) => x_3)
                                  (@Plot.asLegal.{1, 2} J_3
                                    (fun (i : Obj.El.{3} (Probe.obj J_3)) =>
                                      @Card s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i)))))
                                    Card.space
                                    (fun (i : Obj.El.{3} (Probe.obj J_3)) =>
                                      @Card.instLawSpace s G B
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 i)))))
                                    x_3 a_3 J_4)
                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                    @ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)
                                  (@Plot.app.{4, 3, 4, 4} J_4
                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) => Obj.El.{3} (Probe.obj J_4))
                                    (fun (i x : Obj.El.{3} (Probe.obj J_4)) => Obj.El.{3} (Probe.obj J_3))
                                    (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                      instLawElInternalSpaceDyn.{3} (Probe.obj J_4))
                                    (fun (i x : Obj.El.{3} (Probe.obj J_4)) =>
                                      instLawElInternalSpaceDyn.{3} (Probe.obj J_3))
                                    (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                      @ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3)
                                    (@legal_ieval_const.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 J_4)
                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) => i) (plot_id J_4)))))
                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                              @Card.ok s G B
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))
                            (@plot_proof J_4
                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                @Budget.Ok s G B
                                  (@Card.g s G B
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                    (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                              fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                              @Card.ok s G B
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                (x_3 (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))))
                      (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                        @pay s G B M
                          (@Card.full s G B
                            (x
                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                            (x_4 i)
                            (x_1
                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                          (@Card.ok_full s G B
                            (x
                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                            (x_4 i)
                            (x_1
                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                            (x_2
                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                      (@Plot.app.{0, 0, 0, 1} J_4
                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                          @Budget.Ok s G B
                            (@Card.full s G B
                              (x
                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                              (x_4 i)
                              (x_1
                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))))
                        (fun (i : Obj.El.{3} (Probe.obj J_4))
                            (x :
                              @Budget.Ok s G B
                                (@Card.full s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                  (x_4 i)
                                  (x_1
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))) =>
                          Scale.R G)
                        (trivialSpace.{0} Unit) (Space.witness.{1} (internalSpace.{1} Dyn.{0}))
                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                          instLawTrivialSpaceUnit
                            (@Budget.Ok s G B
                              (@Card.full s G B
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                (x_4 i)
                                (x_1
                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))))
                        (fun (i : Obj.El.{3} (Probe.obj J_4))
                            (x :
                              @Budget.Ok s G B
                                (@Card.full s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                  (x_4 i)
                                  (x_1
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))) =>
                          Scale.instLawRWitnessInternalSpaceDyn G)
                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                          @pay s G B M
                            (@Card.full s G B
                              (x
                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                              (x_4 i)
                              (x_1
                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))))
                        (@Plot.app.{2, 0, 2, 1} J_4 (fun (i : Obj.El.{3} (Probe.obj J_4)) => Guard s)
                          (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Guard s) =>
                            @Budget.Ok s G B x → Scale.R G)
                          (internalSpace.{2} Dyn.{1})
                          (Space.hom.{0, 1} (trivialSpace.{0} Unit)
                            (Space.witness.{1} (internalSpace.{1} Dyn.{0})))
                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                            instLawElInternalSpaceDyn.{1} (HFinset.{1} (claims s)))
                          (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Guard s) =>
                            @instLawForallHom.{0, 0, 0, 1} (@Budget.Ok s G B x)
                              (fun (x : @Budget.Ok s G B x) => Scale.R G) (trivialSpace.{0} Unit)
                              (Space.witness.{1} (internalSpace.{1} Dyn.{0}))
                              (instLawTrivialSpaceUnit (@Budget.Ok s G B x)) fun (x : @Budget.Ok s G B x) =>
                              Scale.instLawRWitnessInternalSpaceDyn G)
                          (fun (x : Obj.El.{3} (Probe.obj J_4)) => @pay s G B M) (@legal_pay s G B M J_4)
                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                            @Card.full s G B
                              (x
                                (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                              (x_4 i)
                              (x_1
                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                          (@Plot.app.{2, 1, 2, 2} J_4
                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                              @Sensor s
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))))
                            (fun (i : Obj.El.{3} (Probe.obj J_4))
                                (x :
                                  @Sensor s
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))) =>
                              Guard s)
                            (internalSpace.{2} Dyn.{1}) (internalSpace.{2} Dyn.{1})
                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                              instLawElInternalSpaceDyn.{1}
                                (@sensors s
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))))
                            (fun (i : Obj.El.{3} (Probe.obj J_4))
                                (x :
                                  @Sensor s
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))) =>
                              instLawElInternalSpaceDyn.{1} (HFinset.{1} (claims s)))
                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                              @Card.full s G B
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                (x_4 i))
                            (@Plot.app.{2, 1, 2, 2} J_4
                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                @Card s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))))
                              (fun (i : Obj.El.{3} (Probe.obj J_4))
                                  (x_5 :
                                    @Card s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))) =>
                                @Sensor s
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))) →
                                  Guard s)
                              Card.space
                              (Space.hom.{2, 2} (internalSpace.{2} Dyn.{1}) (internalSpace.{2} Dyn.{1}))
                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                @Card.instLawSpace s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))))
                              (fun (i : Obj.El.{3} (Probe.obj J_4))
                                  (x_5 :
                                    @Card s G B
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))) =>
                                @instLawForallHom.{2, 1, 2, 2}
                                  (@Sensor s
                                    (x
                                      (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                        (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                          (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                            (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))))
                                  (fun
                                      (r :
                                        @Sensor s
                                          (x
                                            (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                    i)))))) =>
                                    Guard s)
                                  (internalSpace.{2} Dyn.{1}) (internalSpace.{2} Dyn.{1})
                                  (instLawElInternalSpaceDyn.{1}
                                    (@sensors s
                                      (x
                                        (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                          (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                            (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                              (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))))
                                  fun
                                    (x :
                                      @Sensor s
                                        (x
                                          (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                            (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                                  i)))))) =>
                                  instLawElInternalSpaceDyn.{1} (HFinset.{1} (claims s)))
                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                @Card.full s G B
                                  (x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))))
                              (@Plot.app.{2, 1, 2, 2} J_4 (fun (i : Obj.El.{3} (Probe.obj J_4)) => Target s)
                                (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Target s) =>
                                  @Card s G B x → @Sensor s x → Guard s)
                                (internalSpace.{2} Dyn.{1})
                                (Space.hom.{2, 2} Card.space
                                  (Space.hom.{2, 2} (internalSpace.{2} Dyn.{1})
                                    (internalSpace.{2} Dyn.{1})))
                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                  instLawElInternalSpaceDyn.{1} (targets s))
                                (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Target s) =>
                                  @instLawForallHom.{2, 1, 2, 2} (@Card s G B x)
                                    (fun (E : @Card s G B x) => @Sensor s x → Guard s) Card.space
                                    (Space.hom.{2, 2} (internalSpace.{2} Dyn.{1})
                                      (internalSpace.{2} Dyn.{1}))
                                    (@Card.instLawSpace s G B x) fun (x_5 : @Card s G B x) =>
                                    (fun (x : Target s) =>
                                        @instLawForallHom.{2, 1, 2, 2} (@Sensor s x)
                                          (fun (r : @Sensor s x) => Guard s) (internalSpace.{2} Dyn.{1})
                                          (internalSpace.{2} Dyn.{1})
                                          (instLawElInternalSpaceDyn.{1} (@sensors s x))
                                          fun (x : @Sensor s x) =>
                                          instLawElInternalSpaceDyn.{1} (HFinset.{1} (claims s)))
                                      x)
                                (fun (x : Obj.El.{3} (Probe.obj J_4)) => @Card.full s G B)
                                (@Card.legal_full s G B J_4)
                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                  x
                                    (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                (@Plot.app.{4, 1, 4, 2} J_4
                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) => Obj.El.{3} (Probe.obj J))
                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Obj.El.{3} (Probe.obj J)) =>
                                    Target s)
                                  (internalSpace.{4} Dyn.{3}) (internalSpace.{2} Dyn.{1})
                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                    instLawElInternalSpaceDyn.{3} (Probe.obj J))
                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Obj.El.{3} (Probe.obj J)) =>
                                    instLawElInternalSpaceDyn.{1} (targets s))
                                  (fun (x_5 : Obj.El.{3} (Probe.obj J_4)) => x)
                                  (@Plot.asLegal.{1, 2} J (fun (i : Obj.El.{3} (Probe.obj J)) => Target s)
                                    (internalSpace.{2} Dyn.{1})
                                    (fun (i : Obj.El.{3} (Probe.obj J)) =>
                                      instLawElInternalSpaceDyn.{1} (targets s))
                                    x a J_4)
                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                    @ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                      (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                                  (@Plot.app.{4, 3, 4, 4} J_4
                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) => Obj.El.{3} (Probe.obj J_1))
                                    (fun (i : Obj.El.{3} (Probe.obj J_4))
                                        (x : Obj.El.{3} (Probe.obj J_1)) =>
                                      Obj.El.{3} (Probe.obj J))
                                    (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                      instLawElInternalSpaceDyn.{3} (Probe.obj J_1))
                                    (fun (i : Obj.El.{3} (Probe.obj J_4))
                                        (x : Obj.El.{3} (Probe.obj J_1)) =>
                                      instLawElInternalSpaceDyn.{3} (Probe.obj J))
                                    (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                      @ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r)
                                    (@legal_ieval_const.{3, 3} (Probe.obj J_1) (Probe.obj J) r J_4)
                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                      @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                        (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))
                                    (@Plot.app.{4, 3, 4, 4} J_4
                                      (fun (i : Obj.El.{3} (Probe.obj J_4)) => Obj.El.{3} (Probe.obj J_2))
                                      (fun (i : Obj.El.{3} (Probe.obj J_4))
                                          (x : Obj.El.{3} (Probe.obj J_2)) =>
                                        Obj.El.{3} (Probe.obj J_1))
                                      (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                      (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                        instLawElInternalSpaceDyn.{3} (Probe.obj J_2))
                                      (fun (i : Obj.El.{3} (Probe.obj J_4))
                                          (x : Obj.El.{3} (Probe.obj J_2)) =>
                                        instLawElInternalSpaceDyn.{3} (Probe.obj J_1))
                                      (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                        @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1)
                                      (@legal_ieval_const.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 J_4)
                                      (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                        @ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                          (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                      (@Plot.app.{4, 3, 4, 4} J_4
                                        (fun (i : Obj.El.{3} (Probe.obj J_4)) => Obj.El.{3} (Probe.obj J_3))
                                        (fun (i : Obj.El.{3} (Probe.obj J_4))
                                            (x : Obj.El.{3} (Probe.obj J_3)) =>
                                          Obj.El.{3} (Probe.obj J_2))
                                        (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                          instLawElInternalSpaceDyn.{3} (Probe.obj J_3))
                                        (fun (i : Obj.El.{3} (Probe.obj J_4))
                                            (x : Obj.El.{3} (Probe.obj J_3)) =>
                                          instLawElInternalSpaceDyn.{3} (Probe.obj J_2))
                                        (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                          @ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2)
                                        (@legal_ieval_const.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 J_4)
                                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                          @ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)
                                        (@Plot.app.{4, 3, 4, 4} J_4
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                            Obj.El.{3} (Probe.obj J_4))
                                          (fun (i x : Obj.El.{3} (Probe.obj J_4)) =>
                                            Obj.El.{3} (Probe.obj J_3))
                                          (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                            instLawElInternalSpaceDyn.{3} (Probe.obj J_4))
                                          (fun (i x : Obj.El.{3} (Probe.obj J_4)) =>
                                            instLawElInternalSpaceDyn.{3} (Probe.obj J_3))
                                          (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                            @ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3)
                                          (@legal_ieval_const.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3
                                            J_4)
                                          (fun (i : Obj.El.{3} (Probe.obj J_4)) => i) (plot_id J_4)))))))
                              (fun (i : Obj.El.{3} (Probe.obj J_4)) => x_4 i) a_4)
                            (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                              x_1
                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                            (@Plot.app.{4, 1, 4, 2} J_4
                              (fun (i : Obj.El.{3} (Probe.obj J_4)) => Obj.El.{3} (Probe.obj J_1))
                              (fun (i : Obj.El.{3} (Probe.obj J_4)) (x_5 : Obj.El.{3} (Probe.obj J_1)) =>
                                @Sensor s (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r x_5)))
                              (internalSpace.{4} Dyn.{3}) (internalSpace.{2} Dyn.{1})
                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                instLawElInternalSpaceDyn.{3} (Probe.obj J_1))
                              (fun (i : Obj.El.{3} (Probe.obj J_4)) (x_5 : Obj.El.{3} (Probe.obj J_1)) =>
                                instLawElInternalSpaceDyn.{1}
                                  (@sensors s (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r x_5))))
                              (fun (x : Obj.El.{3} (Probe.obj J_4)) => x_1)
                              (@Plot.asLegal.{1, 2} J_1
                                (fun (i : Obj.El.{3} (Probe.obj J_1)) =>
                                  @Sensor s (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i)))
                                (internalSpace.{2} Dyn.{1})
                                (fun (i : Obj.El.{3} (Probe.obj J_1)) =>
                                  instLawElInternalSpaceDyn.{1}
                                    (@sensors s (x (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r i))))
                                x_1 a_1 J_4)
                              (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))
                              (@Plot.app.{4, 3, 4, 4} J_4
                                (fun (i : Obj.El.{3} (Probe.obj J_4)) => Obj.El.{3} (Probe.obj J_2))
                                (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Obj.El.{3} (Probe.obj J_2)) =>
                                  Obj.El.{3} (Probe.obj J_1))
                                (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                  instLawElInternalSpaceDyn.{3} (Probe.obj J_2))
                                (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Obj.El.{3} (Probe.obj J_2)) =>
                                  instLawElInternalSpaceDyn.{3} (Probe.obj J_1))
                                (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                  @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1)
                                (@legal_ieval_const.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1 J_4)
                                (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                  @ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))
                                (@Plot.app.{4, 3, 4, 4} J_4
                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) => Obj.El.{3} (Probe.obj J_3))
                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Obj.El.{3} (Probe.obj J_3)) =>
                                    Obj.El.{3} (Probe.obj J_2))
                                  (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                    instLawElInternalSpaceDyn.{3} (Probe.obj J_3))
                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) (x : Obj.El.{3} (Probe.obj J_3)) =>
                                    instLawElInternalSpaceDyn.{3} (Probe.obj J_2))
                                  (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                    @ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2)
                                  (@legal_ieval_const.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2 J_4)
                                  (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                    @ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)
                                  (@Plot.app.{4, 3, 4, 4} J_4
                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) => Obj.El.{3} (Probe.obj J_4))
                                    (fun (i x : Obj.El.{3} (Probe.obj J_4)) => Obj.El.{3} (Probe.obj J_3))
                                    (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3})
                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                                      instLawElInternalSpaceDyn.{3} (Probe.obj J_4))
                                    (fun (i x : Obj.El.{3} (Probe.obj J_4)) =>
                                      instLawElInternalSpaceDyn.{3} (Probe.obj J_3))
                                    (fun (x : Obj.El.{3} (Probe.obj J_4)) =>
                                      @ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3)
                                    (@legal_ieval_const.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 J_4)
                                    (fun (i : Obj.El.{3} (Probe.obj J_4)) => i) (plot_id J_4)))))))
                        (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                          @Card.ok_full s G B
                            (x
                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                            (x_4 i)
                            (x_1
                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                            (x_2
                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                        (@plot_proof J_4
                          (fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                            @Budget.Ok s G B
                              (@Card.full s G B
                                (x
                                  (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                    (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                      (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                        (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                                (x_4 i)
                                (x_1
                                  (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                    (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                      (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))))
                          fun (i : Obj.El.{3} (Probe.obj J_4)) =>
                          @Card.ok_full s G B
                            (x
                              (@ieval.{3, 3} (Probe.obj J_1) (Probe.obj J) r
                                (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                  (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                    (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
                            (x_4 i)
                            (x_1
                              (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r_1
                                (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                  (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i))))
                            (x_2
                              (@ieval.{3, 3} (Probe.obj J_3) (Probe.obj J_2) r_2
                                (@ieval.{3, 3} (Probe.obj J_4) (Probe.obj J_3) r_3 i)))))
