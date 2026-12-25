-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Digit

/-!
# Arc test
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Growth HX
set_option synthInstance.maxSize 4096


namespace RC.Heat.Link
variable {G : Scale} {κ : HX.Sig G} {H : HX G κ} [H.Rolls]
variable {B : G.R} {D : Stage} {M : D.Motion} [D.Strict]
variable {read : ∀ X : H.Obj, X.Sub → X.Sub → G.R}
  {P : Heat H B read M}
  {X Y Z : H.Obj} {x y z : Tower M}

theorem rollTest (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)
    {d e : G.R} {r s : ℝ}
    (hd : HasSt d r) (he : HasSt e s) (hr : 0 ≤ r) (hs : 0 ≤ s)
    {f : X ⟶ₕ Y} {g : X ⟶ₕ Z}
    (h : f.preimage (Y.rollIm d) ≤ g.preimage (Z.rollIm e))
    {a} (ha : a ∈ l.base) (hfa : l.map m f a ∈ m.base.down r) :
    l.map n g a ∈ n.base.down s := by
  have b := brief_rollIm Y hd.bdd
  have c := brief_rollIm Z he.bdd
  rw [← m.lat_rollIm hd hr] at hfa
  rw [← n.lat_rollIm he hs]
  exact ((l.mem_preimage n g c a).mp
    (l.lat_le (b.preimage f) h ((l.mem_preimage m f b a).mpr ⟨ha,hfa⟩))).2

end RC.Heat.Link

namespace Init
open OAI.NumberTheory.RankCircuits.Square
open Play (lip)

variable {u : Cutting}

theorem tile_hot_base (u : Cutting) (s : Stamp) (v) :
    ((u.tile s).hot v).base = (u.plate s).base v :=
  ((u.tile s).link 0).base v

namespace Splice
variable {v : FinPlace u.d.K} {d n w} (s : Splice u v.1 d n w)

def orb (a b : ℝ) :=
  (s.X.link.hot v).map (s.X.link.hot v) (u.z.arc (std v.1) s.x (std a) (std b))

theorem arc (t : Stamp) {r : ℝ} (hr : 0 ≤ r)
    (h : d + r * t.b < t.t * Real.log v.1.val)
    {c} (hc : c ∈ s.Z.B.base v) (k : s.Z.ey t v c ∈ ((u.plate t).base v).down r) :
    s.orb t.a t.b (s.cut c) ∈ (s.X.B.base v).down r := by
  have bound : s.x + std r * (lip t).b ≤ (lip t).t * HPrime.log (std v.1) := by
    rw [Play.lip_b,Play.lip_t,Play.lip_log]
    exact le_of_not_gt (fun g => ((s.cost.add ((HasSt.of_std r).mul (HasSt.of_std t.b))).lt
      ((HasSt.of_std _).mul (HasSt.of_std _))).mp h (.of_le g.le))
  have g := u.z.ey_prefix_eq (u.lip_live t) (u.has v.1) s.Z.width s.X.width s.le
    (e := s.e) (by rw [s.fare]; exact .refl _) (h := std r) (by (set_option backward.isDefEq.respectTransparency false in
                                                                 let q2 := (Play.z u.toPlay).toSettings
                                                                 have q3 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                 let q6 := Scale.v q2.r
                                                                 let q7 := Tropic.Step.one q5
                                                                 have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q6 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                 have q9 := Tropic.Step.cmp_link q5 q6 q6 q7 (And.left q3) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                 have q10 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q7) fun h => std r }) 0 q7 5 rfl rfl
                                                                 have q11 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q7) fun h => std r }) 1 (std r) 5 rfl rfl
                                                                 have q14 := Tropic.checked q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q7) fun h => std r }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1))
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                                                 have q16 := fun (q1 : ¬Scale.Mod q2.G (std r)) => have q12 := (Tropic.Step.cmp_z q5 (Scale.v q2.G) (std r) q7 q1 :); have q13 := (Tropic.Mag.weak _ _ _
                                                                   (Tropic.Step.two q5) _ _ q11 _ _ q10 (And.left (trop_std r)) q12 (Tropic.Mag.twoMark q5 (Scale.v q2.G)) :);
                                                                   have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q11 q1 q9 _ q13 q14 :); (Tropic.Mag.finish _ _ q15 :)
                                                                 exact Classical.byContradiction q16)) (.of_le bound)
  rw [Scale.res_std, Play.lip_a, Play.lip_b] at g
  rw [orb, cut, ← Tower.Hom.comp_apply, ← RC.Heat.Link.map_comp, ← s.X.link.base]
  rw [← s.Z.link.base] at hc
  rw [Strip.ey, ← tile_hot_base] at k
  refine RC.Heat.Link.rollTest _ _ _ (.ofReal _ _) (.ofReal _ _) hr hr ?_ hc k
  rw [← g]
  exact Hom.preimage_mono _ le_sup_right

theorem ends (a : ℝ) (ha : 0 < a) :
    s.orb a a = 0 ∧ s.orb a (a*v.1.val) = (s.X.B.loc v).id := by
  have g := u.z.arc_on (u.has v.1) s.X.width (a := std a) (by (suffices q0 : 0 < a from (by
                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                  have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                                  have q2 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q1 (@Transfer.tr_std ShelfModel.Stage.first ℝ 0)
                                                                  have q3 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std a) _ (fun i => a) q2 (@Transfer.tr_std ShelfModel.Stage.first ℝ a)
                                                                  have q4 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q3
                                                                  exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); exact ha)
  have e : std (a*v.1.val) = std a * HPrime.num (std v.1) := by (suffices q0 : a * Nat.cast v.fst.val = a * Nat.cast v.fst.val from (by
                                                                    set_option backward.isDefEq.respectTransparency false in
                                                                    have q1 := @Transfer.tr_std ShelfModel.Stage.first ℝ (a * Nat.cast v.fst.val)
                                                                    let q2 := std v.fst
                                                                    have q3 := @instMulHy._proof_1 ℝ Real.instMul (std a) (HPrime.num q2)
                                                                    have q4 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                                    have q5 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std a) _ (fun i => a) q4 (@Transfer.tr_std ShelfModel.Stage.first ℝ a)
                                                                    have q6 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat q2)
                                                                    have q7 := @Transfer.tr_std ShelfModel.Stage.first Nat.Primes v.fst
                                                                    have q8 := Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ q2 _ (fun i => v.fst) q4 q7
                                                                    have q9 := Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 q2) _ q8
                                                                    have q10 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat q2) _ (fun i => v.fst.val) q4 q9
                                                                    have q11 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HPrime.num q2) _ (fun i => Nat.cast v.fst.val) q5 (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q10)
                                                                    have q12 := Transfer.tr_eq _ _ _ _ _ _ q1 (Transfer.Prog.rep_read _ _ _ _ _ q3 _ q11)
                                                                    exact Transfer.finish _ _ q12 (fun (q13 : ShelfModel.Sample) => q0))); rfl
  rw [orb, orb, g.left, e, g.right, RC.Heat.Link.map_zero, RC.Heat.Link.map_id]
  exact ⟨rfl,rfl⟩

theorem diff {a b c : ℝ} (h : 0 < a) (i : a ≤ b) (j : b ≤ c) (k : c ≤ a*v.1.val) (x) :
    s.orb a c x - s.orb a b x = s.orb b c x := by
  have g := u.z.arc_step (u.has v.1) s.X.width (a := std a) (b := std b) (c := std c)
    (by (suffices q0 : 0 < a from (by
            set_option backward.isDefEq.respectTransparency false in
            have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
            have q2 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q1 (@Transfer.tr_std ShelfModel.Stage.first ℝ 0)
            have q3 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std a) _ (fun i => a) q2 (@Transfer.tr_std ShelfModel.Stage.first ℝ a)
            have q4 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q3
            exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); exact h) (by (suffices q0 : a ≤ b from (by
                                                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                                                  have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                                                                  have q2 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std a) _ (fun i => a) q1 (@Transfer.tr_std ShelfModel.Stage.first ℝ a)
                                                                                                  have q3 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std b) _ (fun i => b) q2 (@Transfer.tr_std ShelfModel.Stage.first ℝ b)
                                                                                                  have q4 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q3
                                                                                                  exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); exact i)
    (by (suffices q0 : b ≤ c from (by
            set_option backward.isDefEq.respectTransparency false in
            have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
            have q2 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std b) _ (fun i => b) q1 (@Transfer.tr_std ShelfModel.Stage.first ℝ b)
            have q3 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std c) _ (fun i => c) q2 (@Transfer.tr_std ShelfModel.Stage.first ℝ c)
            have q4 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q3
            exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); exact j) (by (suffices q0 : c ≤ a * Nat.cast v.fst.val from (by
                                                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                                                  have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                                                                  have q2 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std c) _ (fun i => c) q1 (@Transfer.tr_std ShelfModel.Stage.first ℝ c)
                                                                                                  let q3 := std v.fst
                                                                                                  have q4 := @instMulHy._proof_1 ℝ Real.instMul (std a) (HPrime.num q3)
                                                                                                  have q5 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std a) _ (fun i => a) q1 (@Transfer.tr_std ShelfModel.Stage.first ℝ a)
                                                                                                  have q6 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat q3)
                                                                                                  have q7 := @Transfer.tr_std ShelfModel.Stage.first Nat.Primes v.fst
                                                                                                  have q8 := Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ q3 _ (fun i => v.fst) q1 q7
                                                                                                  have q9 := Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 q3) _ q8
                                                                                                  have q10 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat q3) _ (fun i => v.fst.val) q1 q9
                                                                                                  have q11 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HPrime.num q3) _ (fun i => Nat.cast v.fst.val) q5
                                                                                                    (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q10)
                                                                                                  have q12 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std a * HPrime.num q3) _ (fun i => a * Nat.cast v.fst.val) q2
                                                                                                    (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q11)
                                                                                                  have q13 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12
                                                                                                  exact Transfer.finish _ _ q13 (fun (q14 : ShelfModel.Sample) => q0))); exact k)
  rw [orb, orb, orb, ← g, RadialView.slice, RC.Heat.Link.map_sub]
  rfl

end OAI.NumberTheory.ShaFiniteness.Init.Splice
