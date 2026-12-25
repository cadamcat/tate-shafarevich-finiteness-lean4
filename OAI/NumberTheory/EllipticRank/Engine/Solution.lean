-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Engine.Toll
public import OAI.NumberTheory.EllipticRank.Engine.Action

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

variable {E F : Card B a} {r : Sensor a}
variable {i : Socket s} {u : Op s}

/-- Shear in a solution; the mixed locked guard now adds no more cost (up to `o`-vanishing) than
the bare guard-plus-output on the fresh socket. -/
theorem toll_free (fresh : E.On i.rangeᶜ) (a : M.Action i.rangeᶜ u)
    (p : M.Knows o E.g (u ▷ F.g))
    (e : M.Knows o E.g {see r 0 (u ⋆ₑ F.x - E.x)}) :
    o.Vanish (M.toll r E F) := by
  have hr := e.sense
  let q := (F.into i).lock r E.x
  have ok : B.Ok q := (F.into i).ok_lock hr E.good
  let t := E.g ⊔ (F.into i).full r
  have ht : B.Ok t := E.ok.sup ((F.into i).ok_full hr)
  have k : M.Knows o t (tilt i u ▷ (E.g ⊔ q)) := by
    have rfl' := Knows.refl (M := M) (o := o) ht
    rw [Op.load_sup,fresh.1.tilt]
    apply rfl'.fst.both
    unfold q Card.lock
    rw [Op.load_sup,Op.load_only,Op.run_see,Op.act_sub,fresh.2.tilt]
    change M.Knows o t (tilt i u ▷ plug i ▷ F.g ⊔
      {see r 0 (tilt i u ⋆ₑ plug i ⋆ₑ F.x - E.x)})
    rw [← Op.mul_load,← Op.mul_act,tilt_plug,Op.add_act,add_sub_assoc]
    have priv : M.Knows o t (plug i ▷ F.g) := rfl'.snd.fst
    exact (priv.load_add (p.up ht le_sup_left) F.ok (.plug i) a.stable).both
      (rfl'.snd.snd.add (e.up ht le_sup_left))
  have width : M.cost t = M.cost E.g + M.cost (F.full r) := by
    unfold t
    rw [M.separate E.ok ((F.into i).ok_full hr) fresh.1 (by
      rw [compl_compl_region]; exact (F.on_into i).full r),M.full_into hr]
  have l := M.mono (k.left.sup k.right) le_sup_right
  rw [a.iso (fun _ => id) (E.ok.sup ok)] at l
  have fee : M.toll r E F = M.cost (E.g ⊔ q) - M.cost t := by
    rw [M.toll_at hr _ _ fresh,width]
    unfold delta q; ring
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1
   have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq2 }
   have qq4 := Tropic.Op.subRow qq3 (Scale.R.val (M.cost (E.g ⊔ q))) (Scale.R.val (M.cost t))
   let qq5 := Scale.R.val (toll M r E F)
   let qq6 := Scale.R.val o.unit
   have qq7 := Tropic.spot_intro qq3 ({ base := 17, env := Tropic.fork qq3 3 (Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => Scale.R.val (M.cost (E.g ⊔ q)) - Scale.R.val (M.cost t)) fun h => Scale.R.val (M.cost t)) (Tropic.fork qq3 2
                                          (fun h => Scale.R.val (M.cost (E.g ⊔ q))) fun h => Tropic.Op.sub qq3 qq5 (Scale.R.val (M.cost (E.g ⊔ q)) - Scale.R.val (M.cost t)))) (Tropic.fork qq3 5 (Tropic.fork qq3 4 (fun h => qq5) fun h =>
     Tropic.Op.sub qq3 (Scale.R.val (M.cost (E.g ⊔ q))) (Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q))))) (Tropic.fork qq3 6 (fun h => Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q)))) (Tropic.fork qq3 7 (fun h =>
     Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q))) - Scale.R.val (M.cost t)) fun h => qq6))) }) 0 (Scale.R.val (M.cost (E.g ⊔ q)) - Scale.R.val (M.cost t)) 17 rfl rfl
   have qq8 := Tropic.spot_intro qq3 ({ base := 17, env := Tropic.fork qq3 3 (Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => Scale.R.val (M.cost (E.g ⊔ q)) - Scale.R.val (M.cost t)) fun h => Scale.R.val (M.cost t)) (Tropic.fork qq3 2
                                          (fun h => Scale.R.val (M.cost (E.g ⊔ q))) fun h => Tropic.Op.sub qq3 qq5 (Scale.R.val (M.cost (E.g ⊔ q)) - Scale.R.val (M.cost t)))) (Tropic.fork qq3 5 (Tropic.fork qq3 4 (fun h => qq5) fun h =>
     Tropic.Op.sub qq3 (Scale.R.val (M.cost (E.g ⊔ q))) (Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q))))) (Tropic.fork qq3 6 (fun h => Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q)))) (Tropic.fork qq3 7 (fun h =>
     Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q))) - Scale.R.val (M.cost t)) fun h => qq6))) }) 1 (Scale.R.val (M.cost t)) 17 rfl rfl
   have qq9 := Tropic.spot_intro qq3 ({ base := 17, env := Tropic.fork qq3 3 (Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => Scale.R.val (M.cost (E.g ⊔ q)) - Scale.R.val (M.cost t)) fun h => Scale.R.val (M.cost t)) (Tropic.fork qq3 2
                                          (fun h => Scale.R.val (M.cost (E.g ⊔ q))) fun h => Tropic.Op.sub qq3 qq5 (Scale.R.val (M.cost (E.g ⊔ q)) - Scale.R.val (M.cost t)))) (Tropic.fork qq3 5 (Tropic.fork qq3 4 (fun h => qq5) fun h =>
     Tropic.Op.sub qq3 (Scale.R.val (M.cost (E.g ⊔ q))) (Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q))))) (Tropic.fork qq3 6 (fun h => Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q)))) (Tropic.fork qq3 7 (fun h =>
     Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q))) - Scale.R.val (M.cost t)) fun h => qq6))) }) 2 (Scale.R.val (M.cost (E.g ⊔ q))) 17 rfl rfl
   have qq10 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ qq7 _ _ qq8 _ _ qq9 qq4)
   have qq11 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro qq3 _ 3 _ 17 rfl rfl) _ _ qq7 _ _ (@Tropic.spot_intro qq3 _ 4 qq5 17 rfl rfl) (@Tropic.Op.subRow qq3 qq5 _)
   have qq12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq10 _ qq11) _ (@Tropic.Lin.rzPlus qq3 _ _ (@Tropic.Lin.radd qq3 _ _ _ (@Tropic.spot_intro qq3 _ 5 _ 17 rfl rfl) _ _ (@Tropic.spot_intro qq3 _ 6 _ 17 rfl rfl) _ _ qq9
     (@Tropic.Op.subRow qq3 _ _)) _ (@Tropic.Lin.radd qq3 _ _ _ (@Tropic.spot_intro qq3 _ 7 _ 17 rfl rfl) _ _ qq8 _ _ (@Tropic.spot_intro qq3 _ 6 _ 17 rfl rfl) (@Tropic.Op.subRow qq3 _ _)))
   have qq13 := @Iff.mp (qq5 = Scale.R.val (M.cost (E.g ⊔ q) - M.cost t)) (Tropic.Good qq3 false false (Tropic.Op.sub qq3 qq5 (Scale.R.val (M.cost (E.g ⊔ q)) - Scale.R.val (M.cost t)))) (@Tropic.Op.eqSub qq3 qq5 _) (@Iff.mp _ _
     (@RTrop.eq G _ _) fee)
   have qq14 := Tropic.spot_intro qq3 ({ base := 17, env := Tropic.fork qq3 3 (Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => Scale.R.val (M.cost (E.g ⊔ q)) - Scale.R.val (M.cost t)) fun h => Scale.R.val (M.cost t)) (Tropic.fork qq3 2
                                           (fun h => Scale.R.val (M.cost (E.g ⊔ q))) fun h => Tropic.Op.sub qq3 qq5 (Scale.R.val (M.cost (E.g ⊔ q)) - Scale.R.val (M.cost t)))) (Tropic.fork qq3 5 (Tropic.fork qq3 4 (fun h => qq5) fun h =>
     Tropic.Op.sub qq3 (Scale.R.val (M.cost (E.g ⊔ q))) (Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q))))) (Tropic.fork qq3 6 (fun h => Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q)))) (Tropic.fork qq3 7 (fun h =>
     Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q))) - Scale.R.val (M.cost t)) fun h => qq6))) }) 3 (Tropic.Op.sub qq3 qq5 (Scale.R.val (M.cost (E.g ⊔ q)) - Scale.R.val (M.cost t))) 17 rfl rfl
   have qq15 := Tropic.Lin.ofGood _ _ _ qq5 _ _ _ qq14 (Tropic.Step.of_zero _ _ true qq13)
   have qq16 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq5 _ qq12) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) qq15
   have qq17 := Tropic.spot_intro qq3 ({ base := 17, env := Tropic.fork qq3 3 (Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => Scale.R.val (M.cost (E.g ⊔ q)) - Scale.R.val (M.cost t)) fun h => Scale.R.val (M.cost t)) (Tropic.fork qq3 2
                                           (fun h => Scale.R.val (M.cost (E.g ⊔ q))) fun h => Tropic.Op.sub qq3 qq5 (Scale.R.val (M.cost (E.g ⊔ q)) - Scale.R.val (M.cost t)))) (Tropic.fork qq3 5 (Tropic.fork qq3 4 (fun h => qq5) fun h =>
     Tropic.Op.sub qq3 (Scale.R.val (M.cost (E.g ⊔ q))) (Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q))))) (Tropic.fork qq3 6 (fun h => Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q)))) (Tropic.fork qq3 7 (fun h =>
     Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q))) - Scale.R.val (M.cost t)) fun h => qq6))) }) 5 (Tropic.Op.sub qq3 (Scale.R.val (M.cost (E.g ⊔ q))) (Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q))))) 17 rfl rfl
   have qq18 := @Iff.mp _ (Tropic.Good qq3 true true (Tropic.Op.sub qq3 (Scale.R.val (M.cost (E.g ⊔ q))) (Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q)))))) (@Tropic.Op.leSub qq3 _ _) (@Iff.mp _ _ (@RTrop.le G _ _) l)
   have qq24 := fun (qq22 : Tropic.Good qq3 false false qq6) => @Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) qq6) (¬Tropic.Good qq3 true true qq6) (Tropic.Op.ltNot qq3 (Tropic.Step.zero qq3) qq6) (Iff.mp (@RTrop.lt G 0 o.unit)
     (@Obs.pos G o)) (Tropic.Step.of_zero qq3 qq6 true qq22)
   have qq27 := Tropic.spot_intro qq3 ({ base := 17, env := Tropic.fork qq3 3 (Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => Scale.R.val (M.cost (E.g ⊔ q)) - Scale.R.val (M.cost t)) fun h => Scale.R.val (M.cost t)) (Tropic.fork qq3 2
                                           (fun h => Scale.R.val (M.cost (E.g ⊔ q))) fun h => Tropic.Op.sub qq3 qq5 (Scale.R.val (M.cost (E.g ⊔ q)) - Scale.R.val (M.cost t)))) (Tropic.fork qq3 5 (Tropic.fork qq3 4 (fun h => qq5) fun h =>
     Tropic.Op.sub qq3 (Scale.R.val (M.cost (E.g ⊔ q))) (Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q))))) (Tropic.fork qq3 6 (fun h => Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q)))) (Tropic.fork qq3 7 (fun h =>
     Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q))) - Scale.R.val (M.cost t)) fun h => qq6))) }) 7 (Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q))) - Scale.R.val (M.cost t)) 17 rfl rfl
   have qq28 := Tropic.spot_intro qq3 ({ base := 17, env := Tropic.fork qq3 3 (Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => Scale.R.val (M.cost (E.g ⊔ q)) - Scale.R.val (M.cost t)) fun h => Scale.R.val (M.cost t)) (Tropic.fork qq3 2
                                           (fun h => Scale.R.val (M.cost (E.g ⊔ q))) fun h => Tropic.Op.sub qq3 qq5 (Scale.R.val (M.cost (E.g ⊔ q)) - Scale.R.val (M.cost t)))) (Tropic.fork qq3 5 (Tropic.fork qq3 4 (fun h => qq5) fun h =>
     Tropic.Op.sub qq3 (Scale.R.val (M.cost (E.g ⊔ q))) (Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q))))) (Tropic.fork qq3 6 (fun h => Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q)))) (Tropic.fork qq3 7 (fun h =>
     Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q))) - Scale.R.val (M.cost t)) fun h => qq6))) }) 8 qq6 17 rfl rfl
   have qq29 := @Iff.mp _ (¬Tropic.Cmp qq3 (Scale.v o.q) qq6 (Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q))) - Scale.R.val (M.cost t))) (@Iff.refl _) (Knows.approx k)
   have qq31 := Tropic.checked qq3 ({ base := 17, env := Tropic.fork qq3 3 (Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => Scale.R.val (M.cost (E.g ⊔ q)) - Scale.R.val (M.cost t)) fun h => Scale.R.val (M.cost t)) (Tropic.fork qq3 2
                                        (fun h => Scale.R.val (M.cost (E.g ⊔ q))) fun h => Tropic.Op.sub qq3 qq5 (Scale.R.val (M.cost (E.g ⊔ q)) - Scale.R.val (M.cost t)))) (Tropic.fork qq3 5 (Tropic.fork qq3 4 (fun h => qq5) fun h =>
     Tropic.Op.sub qq3 (Scale.R.val (M.cost (E.g ⊔ q))) (Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q))))) (Tropic.fork qq3 6 (fun h => Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q)))) (Tropic.fork qq3 7 (fun h =>
     Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q))) - Scale.R.val (M.cost t)) fun h => qq6))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 4)))))) 17 rfl rfl
   have qq36 := @Iff.mp _ (Tropic.Good qq3 true false qq5) (@RTrop.le G 0 (toll M r E F)) (toll_nonneg M hr E F)
   have qq40 := fun (qq1 : ¬Obs.Vanish o (toll M r E F)) => have qq21 := (fun (qq20 : ¬Tropic.Cmp qq3 (Scale.v o.q) qq6 qq5) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq20) :); have qq25 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction qq21) qq24 :); have qq33 := (fun (qq19 : Tropic.Promo qq3 true qq5 (Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q))) - Scale.R.val (M.cost t))) => have qq26 := (Tropic.Step.cmp_link _
     (Tropic.Step.two qq3) _ _ (@Tropic.Step.promo_cmp qq3 qq5 _ _ qq19) qq25 :); have qq30 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq3 _ _ _ qq6 _ qq28 qq5 _ (@Tropic.spot_intro qq3 _ 4 qq5 17 rfl rfl)
     (Classical.byContradiction qq21) qq24 (@Tropic.Mag.rootMark qq3 _)) _ (@Tropic.Mag.weak qq3 _ _ _ qq5 _ (@Tropic.spot_intro qq3 _ 4 qq5 17 rfl rfl) _ _ qq27 (@Tropic.Step.promo_cmp qq3 qq5 _ _ qq19) qq25
     (@Tropic.Mag.twoMark qq3 _)) :); have qq32 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq27 _ _ qq28 qq29 qq26 _ qq30 qq31 :); (Tropic.Mag.finish _ _ qq32 :) :); have qq34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 5))) (Tropic.Lin.ofGood _ _ _ qq5 _ _ _ qq17 qq18) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq27 qq33) :); have qq38 := (fun (qq35 : Tropic.Good qq3 true true qq5) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq21) qq24 (Tropic.Step.sign_zero _ _ qq36 qq35) :);
     (Tropic.Lin.finish qq3 ({ base := 17, env := Tropic.fork qq3 3 (Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => Scale.R.val (M.cost (E.g ⊔ q)) - Scale.R.val (M.cost t)) fun h => Scale.R.val (M.cost t)) (Tropic.fork qq3 2 (fun h =>
                                 Scale.R.val (M.cost (E.g ⊔ q))) fun h => Tropic.Op.sub qq3 qq5 (Scale.R.val (M.cost (E.g ⊔ q)) - Scale.R.val (M.cost t)))) (Tropic.fork qq3 5 (Tropic.fork qq3 4 (fun h => qq5) fun h => Tropic.Op.sub qq3
        (Scale.R.val (M.cost (E.g ⊔ q))) (Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q))))) (Tropic.fork qq3 6 (fun h => Scale.R.val (M.cost (t ⊔ Op.load (tilt i u) (E.g ⊔ q)))) (Tropic.fork qq3 7 (fun h => Scale.R.val (M.cost
        (t ⊔ Op.load (tilt i u) (E.g ⊔ q))) - Scale.R.val (M.cost t)) fun h => qq6))) }) true qq5 true (Tropic.Pack.spot (Nat.pow 17 4)) (@Tropic.spot_intro _ _ 4 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot
        (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Lin.plus _ _ _ _ _ qq16 _ qq34) 0
        (@Tropic.checked qq3 _ _ 17 rfl rfl) qq38 :)
   exact Classical.byContradiction qq40)
