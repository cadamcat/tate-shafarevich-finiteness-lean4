-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Green
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Room
public import OAI.NumberTheory.EllipticRank.XTR.FlagTransfer
public import OAI.NumberTheory.EllipticRank.XTR.Cross

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
variable {H : Scale} {κ' : HX.Sig H} {C' : HX H κ'} {D : Lab C'}
variable {p : G.R} {q : H.R}

/-- Pointwise literal transfer presented as relation on cuts. -/
structure Ladder (V : C.Obj) (p : G.R) (W : C'.Obj) (q : H.R) (L : ℝˢ) where
  aligned : p.val ≼ₐ[q.val] 1 ∧ q.val ≼ₐ[p.val] 1
  budget : 0 ≤ L ∧ L ≼ₐ[p.val] 1
  step : V.Sub → W.Sub → Prop
  top : step ⊤ ⊤
  bot : step ⊥ ⊥
  len {a u} : step a u →
    (u.dim / W.dim).val ≤ₐ[p.val] L * (a.dim / V.dim).val
  imp : ∀ {a a' b b' c u u' v v' w}, step a u → step a' u' → step b v → step b' v' →
    step c w → (bad a a' b b' c / V.dim).val ≺ₐ[p.val] 1 →
      (bad u u' v v' w / W.dim).val ≺ₐ[p.val] 1

namespace Ladder
variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {W : C'.Obj} {L : ℝˢ} (m : Ladder V p W q L)

def cable (Ω : NSA.Obj.{0}) [HFinite Ω] [Testable Ω] [Nonempty Ω]
    (s : 0 < V.dim) (t : 0 < W.dim) :
    Cable (room Ω s) p (room Ω t) q L where
  aligned := m.aligned
  budget := m.budget
  link a u := ∀ i, m.step (a i) (u i)
  top := fun _ => m.top
  bot := fun _ => m.bot
  len := by
    intro a u x
    unfold Cut.dim
    rw [room_mean,room_mean] <;> try (first | (exact fun I => plot_fun fun J r x a_1 => (Plot.app (Plot.app (Sub.legal_dim J) (Plot.app ((room Ω s).legal_V J) a_1 :) :) (Plot.app (Plot.app (Cut.legal_val J)
                                                (legal_auto a J) :) a_1 :) :)) | (exact fun I => plot_fun fun J r x a => (Plot.app (Plot.app (Sub.legal_dim J) (Plot.app ((room Ω t).legal_V J) a :) :) (Plot.app (Plot.app (Cut.legal_val J)
      (legal_auto u J) :) a :) :)))
    exact reval_cross _ (by simp only [div_eq_mul_inv]; exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (Plot.app (Sub.legal_dim J) (legal_auto V J)) (Plot.app (Plot.app (Cut.legal_val J)
                              (legal_auto a J)) a_1))) (legal_auto (dim V)⁻¹ J)) (by simp only [div_eq_mul_inv]; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (Plot.app (Sub.legal_dim J)
                                                                                       (legal_auto W J)) (Plot.app (Plot.app (Cut.legal_val J) (legal_auto u J)) a))) (legal_auto (dim W)⁻¹ J))
      (by rw [HDist.mass_eq]; (set_option backward.isDefEq.respectTransparency false in
                               have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let qq3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }
                               let qq4 := Tropic.Step.one qq3
                               let qq5 : (Tropic.Basis qq3) := { base := 3, env := fun h => qq4 }
                               have qq8 := fun (qq1 : ¬Grow (Scale.R.val p) 1 1) => have qq6 := (Tropic.Step.cmp_z qq3 (Scale.R.val p) qq4 qq4 qq1 :); have qq7 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                 (Tropic.spot_intro qq3 qq5 0 qq4 3 rfl rfl) _ _ (Tropic.spot_intro qq3 qq5 0 qq4 3 rfl rfl) qq1 qq6 _ (Tropic.Mag.zero qq3 qq5 (Scale.R.val p)) (@Tropic.checked qq3 qq5 _ 3 rfl rfl) :);
                                 (Tropic.Mag.finish _ _ qq7 :)
                               exact Classical.byContradiction qq8)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                          have qq2 := fun (qq1 : ¬Scale.Mod G (Scale.R.val p)) => qq1 (@Scale.R.mod G p)
                                                                          exact Classical.byContradiction qq2)) (by 
                                                   (set_option backward.isDefEq.respectTransparency false in
                                                    have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                                    let qq5 := Scale.R.val (dim W)
                                                    have qq7 := fun (qq2 : Tropic.Good qq4 false false qq5) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 0) qq5) (¬Tropic.Good qq4 true true qq5) (Tropic.Op.ltNot qq4
                                                      (Tropic.Step.zero qq4) qq5) (Iff.mp (@RTrop.lt H 0 (dim W)) t) (Tropic.Step.of_zero qq4 qq5 true qq2)
                                                    let qq8 := Tropic.Step.one qq4
                                                    have qq9 := Tropic.Step.cmp_link qq4 (Scale.v H) qq5 qq8 (@Scale.R.mod H (dim W)) qq7
                                                    let qq11 := Tropic.Step.cost qq4 (Scale.R.val q)
                                                    have qq12 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq11) fun h => qq8) (Tropic.fork qq4 2 (fun h => Scale.R.val q) fun h =>
                                                      Scale.R.val p) }) 1 qq8 7 rfl rfl
                                                    have qq13 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ qq12)
                                                    let qq15 := Tropic.Step.two qq4
                                                    have qq18 := fun (qq16 : Tropic.Good qq4 false false qq11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq16)
                                                    have qq20 := Tropic.Mag.ofUnit qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq11) fun h => qq8) (Tropic.fork qq4 2 (fun h => Scale.R.val q) fun h =>
                                                      Scale.R.val p) }) (Scale.v H) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) qq13
                                                    have qq25 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq11) fun h => qq8) (Tropic.fork qq4 2 (fun h => Scale.R.val q) fun h =>
                                                      Scale.R.val p) }) 0 qq11 7 rfl rfl
                                                    have qq26 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq11) fun h => qq8) (Tropic.fork qq4 2 (fun h => Scale.R.val q) fun h =>
                                                      Scale.R.val p) }) 2 (Scale.R.val q) 7 rfl rfl
                                                    have qq30 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq11) fun h => qq8) (Tropic.fork qq4 2 (fun h => Scale.R.val q) fun h =>
                                                      Scale.R.val p) }) 3 (Scale.R.val p) 7 rfl rfl
                                                    have qq32 := Tropic.checked qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq11) fun h => qq8) (Tropic.fork qq4 2 (fun h => Scale.R.val q) fun h =>
                                                      Scale.R.val p) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                      (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                                                    have qq34 := fun (qq1 : ¬Scale.Mod H (Scale.R.val p)) => have qq10 := (Tropic.Step.cmp_z qq4 (Scale.v H) (Scale.R.val p) qq8 qq1 :); have qq24 := (fun
                                                      (qq14 : Tropic.Cmp qq4 qq15 qq11 qq8) => have qq19 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 0 qq11 7 rfl rfl) _ _ qq12 qq14 qq18 (Tropic.Mag.twoMark qq4 (Scale.v H)) :);
                                                      have qq21 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq4 _ 0 qq11 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq20 _ qq19) (@Tropic.checked qq4 _ _ 7 rfl rfl) :);
                                                      have qq22 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 3 _ 7 rfl rfl) _ _ qq12 (And.left (@aligned G κ C H κ' C' V p W q L m)) qq10 qq21 :);
                                                      have qq23 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq12 _ _ (@Tropic.spot_intro qq4 _ 3 _ 7 rfl rfl) qq1 qq9 _ qq22 (@Tropic.checked qq4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ qq23 :) :);
                                                      have qq27 := (Tropic.Mag.weak _ _ _ qq15 _ _ qq25 _ _ qq26 (Tropic.Step.cost_ub _ _ qq24) qq18 (Tropic.Mag.twoMark qq4 (Scale.v H)) :); have qq28 := (Tropic.Mag.plus _ _ _ _ qq27 _
                                                      (@Tropic.Mag.weak qq4 _ _ _ _ _ qq26 qq8 _ qq12 (@Scale.R.mod H q) (@Tropic.Step.cmp_link qq4 qq15 qq11 _ (Tropic.Step.cost_ub _ _ qq24) qq18) (@Tropic.Mag.rootMark qq4 _)) :);
                                                      have qq29 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq4 _ 0 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq20 _ qq28) (@Tropic.checked qq4 _ _ 7 rfl rfl) :);
                                                      have qq31 := (Tropic.Mag.weak _ _ _ _ _ _ qq30 _ _ qq12 (And.left (@aligned G κ C H κ' C' V p W q L m)) qq10 qq29 :);
                                                      have qq33 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq12 _ _ qq30 qq1 qq9 _ qq31 qq32 :); (Tropic.Mag.finish _ _ qq33 :)
                                                    exact Classical.byContradiction qq34)) m.budget.2
      (fun i => m.len (x i))
  go := by
    intro a a' b b' c u u' v v' w x x' y y' z
    rw [go_iff,go_iff]
    unfold stain stat
    rw [room_mean,room_mean] <;> try (first | (exact fun I => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_bad J) (Plot.app ((room Ω t).legal_V J) a :) :) (Plot.app (Plot.app (Cut.legal_val J)
                                                                                         (legal_auto u J) :) a :) :) (Plot.app (Plot.app (Cut.legal_val J) (legal_auto u' J) :) a :) :) (Plot.app (Plot.app (Cut.legal_val J)
                                                                                         (legal_auto v J) :) a :) :) (Plot.app (Plot.app (Cut.legal_val J) (legal_auto v' J) :) a :) :) (Plot.app (Plot.app (Cut.legal_val J)
                                                (legal_auto w J) :) a :) :)) | (exact fun I => plot_fun fun J r x a_1 => (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_bad J) (Plot.app ((room Ω s).legal_V J) a_1 :) :)
                                                                                                                            (Plot.app (Plot.app (Cut.legal_val J) (legal_auto a J) :) a_1 :) :) (Plot.app (Plot.app (Cut.legal_val J)
                                                                                                                            (legal_auto a' J) :) a_1 :) :) (Plot.app (Plot.app (Cut.legal_val J) (legal_auto b J) :) a_1 :) :) (Plot.app
                                                                                                                            (Plot.app (Cut.legal_val J) (legal_auto b' J) :) a_1 :) :) (Plot.app (Plot.app (Cut.legal_val J)
      (legal_auto c J) :) a_1 :) :)))
    intro low
    have k := reval_imp (HDist.measure (HDist.unif Ω))
      (g := fun i => bad (u i) (u' i) (v i) (v' i) (w i) / W.dim)
      (by simp only [div_eq_mul_inv]; exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_bad J) (legal_auto V J)) (Plot.app (Plot.app
            (Cut.legal_val J) (legal_auto a J)) a_1)) (Plot.app (Plot.app (Cut.legal_val J) (legal_auto a' J)) a_1)) (Plot.app (Plot.app (Cut.legal_val J) (legal_auto b J)) a_1)) (Plot.app (Plot.app (Cut.legal_val J)
            (legal_auto b' J)) a_1)) (Plot.app (Plot.app (Cut.legal_val J) (legal_auto c J)) a_1))) (legal_auto (dim V)⁻¹ J))
        (by simp only [div_eq_mul_inv]; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_bad J) (legal_auto W J)) (Plot.app (Plot.app
              (Cut.legal_val J) (legal_auto u J)) a)) (Plot.app (Plot.app (Cut.legal_val J) (legal_auto u' J)) a)) (Plot.app (Plot.app (Cut.legal_val J) (legal_auto v J)) a)) (Plot.app (Plot.app (Cut.legal_val J) (legal_auto v' J)) a))
              (Plot.app (Plot.app (Cut.legal_val J) (legal_auto w J)) a))) (legal_auto (dim W)⁻¹ J))
      (by rw [HDist.mass_eq]; (set_option backward.isDefEq.respectTransparency false in
                               have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let qq3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }
                               let qq4 := Tropic.Step.one qq3
                               let qq5 : (Tropic.Basis qq3) := { base := 3, env := fun h => qq4 }
                               have qq8 := fun (qq1 : ¬Grow (Scale.R.val p) 1 1) => have qq6 := (Tropic.Step.cmp_z qq3 (Scale.R.val p) qq4 qq4 qq1 :); have qq7 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                 (Tropic.spot_intro qq3 qq5 0 qq4 3 rfl rfl) _ _ (Tropic.spot_intro qq3 qq5 0 qq4 3 rfl rfl) qq1 qq6 _ (Tropic.Mag.zero qq3 qq5 (Scale.R.val p)) (@Tropic.checked qq3 qq5 _ 3 rfl rfl) :);
                                 (Tropic.Mag.finish _ _ qq7 :)
                               exact Classical.byContradiction qq8))
      (by (set_option backward.isDefEq.respectTransparency false in
           have qq2 := fun (qq1 : ¬Scale.Mod G (Scale.R.val p)) => qq1 (@Scale.R.mod G p)
           exact Classical.byContradiction qq2)) (by (set_option backward.isDefEq.respectTransparency false in
                                                      rename_i qqi1 qqi2 qqi3
                                                      have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                                      let qq5 := Tropic.Step.one qq4
                                                      have qq7 := fun (qq2 : Tropic.Cmp qq4 (Scale.R.val p) qq5 (Scale.R.val (ravg fun w => bad (a.val w) (a'.val w) (b.val w) (b'.val w) (c.val w) / dim V))) => Iff.mp (@Iff.refl _) low
                                                        (@Iff.mpr _ _ (@RTrop.grow G p _ _) qq2)
                                                      let qq9 := Tropic.Step.cost qq4 (Scale.R.val q)
                                                      have qq10 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq9) fun h => qq5) (Tropic.fork qq4 2 (fun h => Scale.R.val q) fun h =>
                                                        Scale.R.val p) }) 1 qq5 7 rfl rfl
                                                      have qq11 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ qq10)
                                                      let qq13 := Tropic.Step.two qq4
                                                      have qq16 := fun (qq14 : Tropic.Good qq4 false false qq9) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq14)
                                                      have qq18 := Tropic.Mag.ofUnit qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq9) fun h => qq5) (Tropic.fork qq4 2 (fun h => Scale.R.val q) fun h =>
                                                        Scale.R.val p) }) (Scale.v H) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) qq11
                                                      have qq23 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq9) fun h => qq5) (Tropic.fork qq4 2 (fun h => Scale.R.val q) fun h =>
                                                        Scale.R.val p) }) 0 qq9 7 rfl rfl
                                                      have qq24 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq9) fun h => qq5) (Tropic.fork qq4 2 (fun h => Scale.R.val q) fun h =>
                                                        Scale.R.val p) }) 2 (Scale.R.val q) 7 rfl rfl
                                                      have qq28 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq9) fun h => qq5) (Tropic.fork qq4 2 (fun h => Scale.R.val q) fun h =>
                                                        Scale.R.val p) }) 3 (Scale.R.val p) 7 rfl rfl
                                                      have qq30 := Tropic.checked qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq9) fun h => qq5) (Tropic.fork qq4 2 (fun h => Scale.R.val q) fun h =>
                                                        Scale.R.val p) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                        (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                                                      have qq32 := fun (qq1 : ¬Scale.Mod H (Scale.R.val p)) => have qq8 := (Tropic.Step.cmp_z qq4 (Scale.v H) (Scale.R.val p) qq5 qq1 :); have qq22 := (fun
                                                        (qq12 : Tropic.Cmp qq4 qq13 qq9 qq5) => have qq17 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 0 qq9 7 rfl rfl) _ _ qq10 qq12 qq16 (Tropic.Mag.twoMark qq4 (Scale.v H)) :);
                                                        have qq19 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq4 _ 0 qq9 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq18 _ qq17) (@Tropic.checked qq4 _ _ 7 rfl rfl) :);
                                                        have qq20 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 3 _ 7 rfl rfl) _ _ qq10 (And.left (@aligned G κ C H κ' C' V p W q L m)) qq8 qq19 :);
                                                        have qq21 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq10 _ _ (@Tropic.spot_intro qq4 _ 3 _ 7 rfl rfl) qq1 (Tropic.Step.cmp_z _ _ _ _ qq7) _ qq20 (@Tropic.checked qq4 _ _ 7 rfl rfl) :);
                                                        (Tropic.Mag.finish _ _ qq21 :) :); have qq25 := (Tropic.Mag.weak _ _ _ qq13 _ _ qq23 _ _ qq24 (Tropic.Step.cost_ub _ _ qq22) qq16 (Tropic.Mag.twoMark qq4 (Scale.v H)) :);
                                                        have qq26 := (Tropic.Mag.plus _ _ _ _ qq25 _ (@Tropic.Mag.weak qq4 _ _ _ _ _ qq24 qq5 _ qq10 (@Scale.R.mod H q) (@Tropic.Step.cmp_link qq4 qq13 qq9 _
                                                        (Tropic.Step.cost_ub _ _ qq22) qq16) (@Tropic.Mag.rootMark qq4 _)) :); have qq27 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq4 _ 0 _ 7 rfl rfl) _
                                                        (Tropic.Mag.plus _ _ _ _ qq18 _ qq26) (@Tropic.checked qq4 _ _ 7 rfl rfl) :); have qq29 := (Tropic.Mag.weak _ _ _ _ _ _ qq28 _ _ qq10 (And.left
                                                        (@aligned G κ C H κ' C' V p W q L m)) qq8 qq27 :); have qq31 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq10 _ _ qq28 qq1 (Tropic.Step.cmp_z _ _ _ _ qq7) _ qq29 qq30 :);
                                                        (Tropic.Mag.finish _ _ qq31 :)
                                                      exact Classical.byContradiction qq32))
      (fun _ => div_nonneg (bad_bounds ..).1 s.le) (fun _ => div_nonneg (bad_bounds ..).1 t.le)
      (fun i => by (set_option backward.isDefEq.respectTransparency false in
                    rename_i qqi1 qqi2 qqi3
                    let qq2 := bad (u.val i) (u'.val i) (v.val i) (v'.val i) (w.val i)
                    have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let qq5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                    let qq6 := Scale.R.val (dim W)
                    let qq7 := Tropic.Op.inv qq5 qq6
                    have qq11 := fun (qq3 : Tropic.Good qq5 false false qq6) => have qq8 := (Iff.mpr (Tropic.Step.inv_good qq5 qq6 qq7 rfl false false) qq3 :); have qq9 := (Iff.mp (Tropic.Step.inv_good qq5 qq6 qq7 rfl true true)
                      (Tropic.Step.of_zero _ _ true qq8) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 0) qq6) (¬Tropic.Good qq5 true true qq6) (Tropic.Op.ltNot qq5 (Tropic.Step.zero qq5) qq6) (Iff.mp (@RTrop.lt H 0
                                                                (dim W)) t) qq9 :)
                    let qq12 := Tropic.Step.one qq5
                    have qq13 := Tropic.Step.cmp_link qq5 (Scale.v H) qq6 qq12 (@Scale.R.mod H (dim ((room Ω t).V i))) qq11
                    let qq14 := Scale.R.val qq2
                    let qq15 := qq14 / qq6
                    have qq16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
                    have qq17 := Tropic.spot_intro qq5 (@Tropic.Basis.mk qq5 (nat_lit 17) (@Tropic.fork qq5 (nat_lit 2) (Tropic.fork qq5 0 (fun h => qq12) (Tropic.fork qq5 1 (fun h => qq15) fun h => qq6)) (@Tropic.fork qq5 (nat_lit 4)
                      (Tropic.fork qq5 3 (fun h => qq7) fun h => qq14) (@Tropic.fork qq5 (nat_lit 5) (fun (h : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 5) (Scale.R.val (dim
                      ((room Ω t).V i)))) (fun (h : ℕ) => @Tropic.Op.sub qq5 qq14 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 5) (Scale.R.val (dim
                      ((room Ω t).V i))))))))) 2 qq6 17 rfl rfl
                    have qq18 := Tropic.spot_intro qq5 (@Tropic.Basis.mk qq5 (nat_lit 17) (@Tropic.fork qq5 (nat_lit 2) (Tropic.fork qq5 0 (fun h => qq12) (Tropic.fork qq5 1 (fun h => qq15) fun h => qq6)) (@Tropic.fork qq5 (nat_lit 4)
                      (Tropic.fork qq5 3 (fun h => qq7) fun h => qq14) (@Tropic.fork qq5 (nat_lit 5) (fun (h : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 5) (Scale.R.val (dim
                      ((room Ω t).V i)))) (fun (h : ℕ) => @Tropic.Op.sub qq5 qq14 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 5) (Scale.R.val (dim
                      ((room Ω t).V i))))))))) 3 qq7 17 rfl rfl
                    have qq19 := Tropic.Mag.ofInv _ _ _ _ qq17 _ _ qq18 (@Eq.refl (Hy ℝ) qq7) qq11
                    have qq20 := Tropic.Mag.ofUnit _ _ (Scale.R.val p) _ (Tropic.Mag.negUnit _ _ _ qq19)
                    have qq21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ _ _ (@Tropic.Mag.ofOne qq5 _ _ (@Tropic.spot_intro qq5 _ 0 qq12 17 rfl rfl))) _ qq20
                    have qq23 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale qq5 _ _ _ (@Tropic.spot_intro qq5 _ 5 _ 17 rfl rfl) qq6 _ qq17 1 5 (@Tropic.Op.scaleMul qq5 _ qq6 _ 1 5 rfl (@Tropic.Op.castRow qq5 5)))
                    have qq24 := Tropic.Lin.rzPlus _ _ _ qq23 _ (@Tropic.Lin.radd qq5 _ _ _ (@Tropic.spot_intro qq5 _ 6 _ 17 rfl rfl) _ _ (@Tropic.spot_intro qq5 _ 5 _ 17 rfl rfl) qq14 _ (@Tropic.spot_intro qq5 _ 4 qq14 17 rfl rfl)
                      (@Tropic.Op.subRow qq5 qq14 _))
                    have qq25 := @Iff.mp (qq14 ≤ Scale.R.val (5 * dim ((room Ω t).V i))) (@Tropic.Good qq5 true true (@Tropic.Op.sub qq5 qq14 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
                      (@Scale.R.val H 5) (Scale.R.val (dim ((room Ω t).V i)))))) (@Tropic.Op.leSub qq5 qq14 _) (@Iff.mp _ _ (@RTrop.le H qq2 _) (@And.right _ _ (@bad_bounds H κ' C' _ _ _ _ _ _)))
                    have qq26 := Tropic.spot_intro qq5 (@Tropic.Basis.mk qq5 (nat_lit 17) (@Tropic.fork qq5 (nat_lit 2) (Tropic.fork qq5 0 (fun h => qq12) (Tropic.fork qq5 1 (fun h => qq15) fun h => qq6)) (@Tropic.fork qq5 (nat_lit 4)
                      (Tropic.fork qq5 3 (fun h => qq7) fun h => qq14) (@Tropic.fork qq5 (nat_lit 5) (fun (h : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 5) (Scale.R.val (dim
                      ((room Ω t).V i)))) (fun (h : ℕ) => @Tropic.Op.sub qq5 qq14 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 5) (Scale.R.val (dim ((room Ω t).V i))))))))) 6
                      (@Tropic.Op.sub qq5 qq14 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 5) (Scale.R.val (dim ((room Ω t).V i))))) 17 rfl rfl
                    have qq31 := @Iff.mp _ (Tropic.Good qq5 true false qq14) (@RTrop.le H 0 qq2) (@And.left _ _ (@bad_bounds H κ' C' _ _ _ _ _ _))
                    have qq43 := Tropic.spot_intro qq5 (@Tropic.Basis.mk qq5 (nat_lit 17) (@Tropic.fork qq5 (nat_lit 2) (Tropic.fork qq5 0 (fun h => qq12) (Tropic.fork qq5 1 (fun h => qq15) fun h => qq6)) (@Tropic.fork qq5 (nat_lit 4)
                      (Tropic.fork qq5 3 (fun h => qq7) fun h => qq14) (@Tropic.fork qq5 (nat_lit 5) (fun (h : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 5) (Scale.R.val (dim
                      ((room Ω t).V i)))) (fun (h : ℕ) => @Tropic.Op.sub qq5 qq14 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 5) (Scale.R.val (dim
                      ((room Ω t).V i))))))))) 0 qq12 17 rfl rfl
                    have qq44 := Tropic.spot_intro qq5 (@Tropic.Basis.mk qq5 (nat_lit 17) (@Tropic.fork qq5 (nat_lit 2) (Tropic.fork qq5 0 (fun h => qq12) (Tropic.fork qq5 1 (fun h => qq15) fun h => qq6)) (@Tropic.fork qq5 (nat_lit 4)
                      (Tropic.fork qq5 3 (fun h => qq7) fun h => qq14) (@Tropic.fork qq5 (nat_lit 5) (fun (h : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 5) (Scale.R.val (dim
                      ((room Ω t).V i)))) (fun (h : ℕ) => @Tropic.Op.sub qq5 qq14 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 5) (Scale.R.val (dim
                      ((room Ω t).V i))))))))) 1 qq15 17 rfl rfl
                    have qq45 := Tropic.checked qq5 (@Tropic.Basis.mk qq5 (nat_lit 17) (@Tropic.fork qq5 (nat_lit 2) (Tropic.fork qq5 0 (fun h => qq12) (Tropic.fork qq5 1 (fun h => qq15) fun h => qq6)) (@Tropic.fork qq5 (nat_lit 4)
                      (Tropic.fork qq5 3 (fun h => qq7) fun h => qq14) (@Tropic.fork qq5 (nat_lit 5) (fun (h : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 5) (Scale.R.val (dim
                      ((room Ω t).V i)))) (fun (h : ℕ) => @Tropic.Op.sub qq5 qq14 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 5) (Scale.R.val (dim ((room Ω t).V i)))))))))
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 3)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))))) 17 rfl rfl
                    have qq47 := fun (qq1 : ¬Grow (Scale.R.val p) (Scale.R.val (qq2 / dim W)) 1) => have qq34 := (fun (qq30 : Tropic.Good qq5 true true qq14) => have qq32 := (Tropic.Step.prod_left qq5 qq14 qq7 qq15
                      (Tropic.Op.divRow qq5 qq14 qq6) (Tropic.Step.sign_zero _ _ qq31 qq30) :); (Tropic.Step.cmp_z qq5 (Scale.R.val p) qq15 qq12 qq1 qq32 :) :); have qq36 := (fun (qq22 : ¬Tropic.Cmp qq5 (Tropic.Step.two qq5) qq14 qq6) =>
                      have qq27 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ qq17 qq22) 5 :); have qq28 := (Tropic.Lin.plus _ _ _ _ _ qq27 (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Lin.ofGood _ _ _ qq14 _ _ _ qq26 qq25) :); have qq29 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq14 _ qq24) _ qq28 :); (Tropic.Lin.finish qq5
                      (@Tropic.Basis.mk qq5 (nat_lit 17) (@Tropic.fork qq5 (nat_lit 2) (Tropic.fork qq5 0 (fun h => qq12) (Tropic.fork qq5 1 (fun h => qq15) fun h => qq6)) (@Tropic.fork qq5 (nat_lit 4) (Tropic.fork qq5 3 (fun h => qq7)
                      fun h => qq14) (@Tropic.fork qq5 (nat_lit 5) (fun (h : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 5) (Scale.R.val (dim ((room Ω t).V i)))) (fun (h : ℕ) =>
                      @Tropic.Op.sub qq5 qq14 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 5) (Scale.R.val (dim ((room Ω t).V i))))))))) true qq14 true (Tropic.Pack.spot (Nat.pow 17 4))
                      (@Tropic.spot_intro qq5 _ 4 qq14 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                      (Tropic.Pack.spot (Nat.pow 17 2)) 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus
                      (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) 5) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) qq29 0 (@Tropic.checked qq5 _ _ 17 rfl rfl) qq34 :) :); have qq40 := (fun
                      (qq37 : Tropic.Good qq5 false false qq14) => have qq38 := (Tropic.Step.prod_left qq5 qq14 qq7 qq15 (Tropic.Op.divRow qq5 qq14 qq6) qq37 :); (Tropic.Step.cmp_z qq5 (Scale.R.val p) qq15 qq12 qq1 qq38 :) :);
                      have qq41 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq5 _ 4 qq14 17 rfl rfl) _ _ qq17 (Classical.byContradiction qq36) qq40 (Tropic.Mag.twoMark qq5 (Scale.R.val p)) :); have qq42 := (Tropic.Mag.plus _ _ _ _
                      (@Tropic.Mag.ofUnit qq5 _ _ _ (@Tropic.Mag.ofMul qq5 _ qq14 _ (@Tropic.spot_intro qq5 _ 4 qq14 17 rfl rfl) qq7 _ qq18 qq15 _ (@Tropic.spot_intro qq5 _ 1 qq15 17 rfl rfl) (@Tropic.Op.divRow qq5 qq14 qq6)
                      (@Tropic.Step.cmp_z qq5 _ qq15 qq12 qq1))) _ qq41 :); have qq46 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq43 _ _ qq44 qq1 qq13 _ (Tropic.Mag.plus _ _ _ _ qq21 _ qq42) qq45 :); (Tropic.Mag.finish _ _ qq46 :)
                    exact Classical.byContradiction qq47))
      (fun i => m.imp (x i) (x' i) (y i) (y' i) (z i))
      (by (set_option backward.isDefEq.respectTransparency false in
           rename_i qqi1 qqi2 qqi3
           have qq2 := @instModMassMeasure Ω G (HDist.unif Ω)
           let qq3 := Scale.R.val (reval (HDist.measure (HDist.unif Ω)) fun x => bad (a.val x) (a'.val x) (b.val x) (b'.val x) (c.val x) / dim V)
           have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
           let qq6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
           let qq7 := Tropic.Step.one qq6
           have qq9 := fun (qq4 : Tropic.Cmp qq6 (Scale.R.val p) qq7 qq3) => Iff.mp (@Iff.refl _) low (@Iff.mpr _ _ (@RTrop.grow G p _ _) qq4)
           have qq10 := @Iff.mpr _ (¬Tropic.Cmp qq6 (Scale.R.val p) qq7 qq3) (Iff.refl (¬Grow (Scale.R.val p) 1 qq3)) qq9
           have qq11 := fun (qq1 : ¬Much (Scale.R.val p) qq3 1) => qq1 qq10
           exact Classical.byContradiction qq11))
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 qqi3
     let qq2 := ravg fun w_1 => bad (u.val w_1) (u'.val w_1) (v.val w_1) (v'.val w_1) (w.val w_1) / dim W
     have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
     let qq7 := Tropic.Step.one qq6
     let qq10 := Tropic.Step.cost qq6 (Scale.R.val q)
     have qq11 := Tropic.spot_intro qq6 ({ base := 7, env := Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq10) fun h => qq7) (Tropic.fork qq6 2 (fun h => Scale.R.val q) fun h => Scale.R.val qq2) }) 1 qq7 7 rfl rfl
     have qq12 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ qq11)
     let qq14 := Tropic.Step.two qq6
     have qq17 := fun (qq15 : Tropic.Good qq6 false false qq10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq15)
     have qq19 := Tropic.Mag.ofUnit qq6 ({ base := 7, env := Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq10) fun h => qq7) (Tropic.fork qq6 2 (fun h => Scale.R.val q) fun h => Scale.R.val qq2) }) (Scale.R.val p) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 7 1))) qq12
     have qq24 := Tropic.spot_intro qq6 ({ base := 7, env := Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq10) fun h => qq7) (Tropic.fork qq6 2 (fun h => Scale.R.val q) fun h => Scale.R.val qq2) }) 0 qq10 7 rfl rfl
     have qq25 := Tropic.spot_intro qq6 ({ base := 7, env := Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq10) fun h => qq7) (Tropic.fork qq6 2 (fun h => Scale.R.val q) fun h => Scale.R.val qq2) }) 2 (Scale.R.val q) 7 rfl rfl
     have qq29 := Tropic.spot_intro qq6 ({ base := 7, env := Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq10) fun h => qq7) (Tropic.fork qq6 2 (fun h => Scale.R.val q) fun h => Scale.R.val qq2) }) 3 (Scale.R.val qq2) 7 rfl rfl
     have qq30 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.R.val p) qq7 (Scale.R.val qq2)) (@Iff.refl _) k
     have qq32 := Tropic.checked qq6 ({ base := 7, env := Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq10) fun h => qq7) (Tropic.fork qq6 2 (fun h => Scale.R.val q) fun h => Scale.R.val qq2) }) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
     have qq34 := fun (qq1 : ¬Much q qq2 1) => have qq4 := (fun (qq3 : ¬Grow q 1 qq2) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq3) :); have qq8 := (@Iff.mp _ (Tropic.Cmp qq6 (Scale.R.val q) qq7 (Scale.R.val qq2)) (@RTrop.grow H q 1 qq2)
       (Classical.byContradiction qq4) :); have qq9 := (Tropic.Step.cmp_link _ _ _ _ qq8 (@Tropic.Step.cmp_z qq6 _ qq7 _ (@Iff.mp _ _ (@Iff.refl _) k)) :); have qq23 := (fun (qq13 : Tropic.Cmp qq6 qq14 qq10 qq7) =>
       have qq18 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq6 _ 0 qq10 7 rfl rfl) _ _ qq11 qq13 qq17 (Tropic.Mag.twoMark qq6 (Scale.R.val p)) :); have qq20 := (Tropic.Mag.forceMark _ _ _ _ _
       (@Tropic.spot_intro qq6 _ 0 qq10 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq19 _ qq18) (@Tropic.checked qq6 _ _ 7 rfl rfl) :); have qq21 := (Tropic.Mag.weak _ _ _ _ _ _ qq11 _ _ (@Tropic.spot_intro qq6 _ 3 _ 7 rfl rfl) qq8
       (@Tropic.Step.cmp_z qq6 _ qq7 _ (@Iff.mp _ _ (@Iff.refl _) k)) qq20 :); have qq22 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq6 _ 3 _ 7 rfl rfl) _ _ qq11 (@Iff.mp _ _ (@Iff.refl _) k) qq9 _ qq21
       (@Tropic.checked qq6 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ qq22 :) :); have qq26 := (Tropic.Mag.weak _ _ _ qq14 _ _ qq24 _ _ qq25 (Tropic.Step.cost_ub _ _ qq23) qq17 (Tropic.Mag.twoMark qq6 (Scale.R.val p)) :);
       have qq27 := (Tropic.Mag.plus _ _ _ _ qq26 _ (@Tropic.Mag.weak qq6 _ _ _ _ _ qq25 qq7 _ qq11 (@And.right _ _ (@aligned G κ C H κ' C' V p W q L m)) (@Tropic.Step.cmp_link qq6 qq14 qq10 _ (Tropic.Step.cost_ub _ _ qq23) qq17)
       (@Tropic.Mag.rootMark qq6 _)) :); have qq28 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq6 _ 0 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq19 _ qq27) (@Tropic.checked qq6 _ _ 7 rfl rfl) :);
       have qq31 := (Tropic.Mag.weak _ _ _ _ _ _ qq11 _ _ qq29 qq8 (Tropic.Step.cmp_z _ _ _ _ qq30) qq28 :); have qq33 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq29 _ _ qq11 qq30 qq9 _ qq31 qq32 :); (Tropic.Mag.finish _ _ qq33 :)
     exact Classical.byContradiction qq34)

theorem pull {s : 0 < V.dim} {t : 0 < W.dim} {X : (room Ω s).Ray} {U : (room Ω t).Ray}
    (x : (m.cable Ω s t).Wire X U) (g : HPerm Ω) :
    (m.cable Ω s t).Wire (X.pull g) (U.pull g) :=
  ⟨x.src.pull g,x.dst.pull g,fun i w => x.cut i (g w)⟩

variable {I : Type} {X : I → V.Flag} {Y : I → W.Flag}

theorem of_transfer {T : Scale}
    (a : p.val ≼ₐ[T.v] 1 ∧ T.v ≼ₐ[p.val] 1)
    (b : q.val ≼ₐ[T.v] 1 ∧ T.v ≼ₐ[q.val] 1)
    (m : 0 ≤ L ∧ T.Mod L) (h : FlagTransfer T L X Y)
    [Nonempty I] :
    ∃ m : Ladder V p W q L, ∀ i t, m.step ((X i).cut t) ((Y i).cut t) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨j,x⟩ := (X i).grain
  obtain ⟨k,y⟩ := (Y i).grain
  refine ⟨⟨by (set_option backward.isDefEq.respectTransparency false in
               have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
               let qq4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
               let qq5 := Tropic.Step.one qq4
               have qq9 := fun (qq7 : Tropic.Good qq4 false false qq5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true qq7)
               let qq10 := Tropic.Step.cost qq4 (Scale.v T)
               have qq11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
               have qq12 := Tropic.spot_intro qq4 ({ base := 11, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq10) (Tropic.fork qq4 1 (fun h => qq5) fun h => Scale.v T)) (Tropic.fork qq4 4 (Tropic.fork qq4 3 (fun h =>
                 Scale.R.val q) fun h => Scale.R.val p) (Tropic.fork qq4 5 (fun h => 2) fun h => Tropic.Op.sub qq4 2 (Scale.v T))) }) 1 qq5 11 rfl rfl
               have qq13 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ qq12)
               let qq15 := Tropic.Step.two qq4
               have qq18 := fun (qq16 : Tropic.Good qq4 false false qq10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq16)
               have qq20 := Tropic.Mag.ofUnit qq4 ({ base := 11, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq10) (Tropic.fork qq4 1 (fun h => qq5) fun h => Scale.v T)) (Tropic.fork qq4 4 (Tropic.fork qq4 3 (fun h =>
                 Scale.R.val q) fun h => Scale.R.val p) (Tropic.fork qq4 5 (fun h => 2) fun h => Tropic.Op.sub qq4 2 (Scale.v T))) }) (Scale.R.val q) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) qq13
               have qq25 := Tropic.spot_intro qq4 ({ base := 11, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq10) (Tropic.fork qq4 1 (fun h => qq5) fun h => Scale.v T)) (Tropic.fork qq4 4 (Tropic.fork qq4 3 (fun h =>
                 Scale.R.val q) fun h => Scale.R.val p) (Tropic.fork qq4 5 (fun h => 2) fun h => Tropic.Op.sub qq4 2 (Scale.v T))) }) 0 qq10 11 rfl rfl
               have qq26 := Tropic.spot_intro qq4 ({ base := 11, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq10) (Tropic.fork qq4 1 (fun h => qq5) fun h => Scale.v T)) (Tropic.fork qq4 4 (Tropic.fork qq4 3 (fun h =>
                 Scale.R.val q) fun h => Scale.R.val p) (Tropic.fork qq4 5 (fun h => 2) fun h => Tropic.Op.sub qq4 2 (Scale.v T))) }) 2 (Scale.v T) 11 rfl rfl
               have qq29 := Tropic.Lin.ofZero _ _ true qq5 _ (@Tropic.Lin.rzPlus qq4 _ _ (@Tropic.Lin.rscale qq4 _ _ _ (@Tropic.spot_intro qq4 _ 5 _ 11 rfl rfl) qq5 _ qq12 1 2 (@Tropic.Op.castRow qq4 2)) _ (@Tropic.Lin.radd qq4 _ _ _
                 (@Tropic.spot_intro qq4 _ 6 _ 11 rfl rfl) _ _ qq26 _ _ (@Tropic.spot_intro qq4 _ 5 _ 11 rfl rfl) (@Tropic.Op.subRow qq4 _ _)))
               have qq30 := Tropic.spot_intro qq4 ({ base := 11, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq10) (Tropic.fork qq4 1 (fun h => qq5) fun h => Scale.v T)) (Tropic.fork qq4 4 (Tropic.fork qq4 3 (fun h =>
                 Scale.R.val q) fun h => Scale.R.val p) (Tropic.fork qq4 5 (fun h => 2) fun h => Tropic.Op.sub qq4 2 (Scale.v T))) }) 6 (Tropic.Op.sub qq4 2 (Scale.v T)) 11 rfl rfl
               have qq31 := @Iff.mp _ (Tropic.Good qq4 true true (Tropic.Op.sub qq4 2 (Scale.v T))) (Tropic.Op.leSub qq4 2 (Scale.v T)) (Scale.two_le T)
               have qq34 := fun (qq28 : ¬Tropic.Promo qq4 true qq5 (Scale.v T)) => have qq32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq26 qq28) (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofGood _ _ _ qq5 _ _ _ qq30 qq31) :);
                 (Tropic.Lin.finish qq4 ({ base := 11, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq10) (Tropic.fork qq4 1 (fun h => qq5) fun h => Scale.v T)) (Tropic.fork qq4 4 (Tropic.fork qq4 3 (fun h => Scale.R.val q)
                    fun h => Scale.R.val p) (Tropic.fork qq4 5 (fun h => 2) fun h => Tropic.Op.sub qq4 2 (Scale.v T))) }) true qq5 true (Tropic.Pack.spot (Nat.pow 11 1)) qq12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot
                    (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))))
                    (Tropic.Lin.plus _ _ _ _ _ qq29 _ qq32) 1 (@Tropic.checked qq4 _ _ 11 rfl rfl) (Tropic.Step.pos_one qq4) :)
               have qq35 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq34)
               have qq36 := Tropic.Mag.weak _ _ _ _ _ _ qq26 _ _ qq12 (And.right b) (Tropic.Step.cmp_link _ qq15 _ _ qq35 qq9) (Tropic.Mag.rootMark qq4 (Scale.R.val q))
               have qq39 := Tropic.spot_intro qq4 ({ base := 11, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq10) (Tropic.fork qq4 1 (fun h => qq5) fun h => Scale.v T)) (Tropic.fork qq4 4 (Tropic.fork qq4 3 (fun h =>
                 Scale.R.val q) fun h => Scale.R.val p) (Tropic.fork qq4 5 (fun h => 2) fun h => Tropic.Op.sub qq4 2 (Scale.v T))) }) 4 (Scale.R.val p) 11 rfl rfl
               have qq42 := fun (qq6 : ¬Tropic.Cmp qq4 (Scale.R.val q) (Scale.R.val p) qq5) => have qq24 := (fun (qq14 : Tropic.Cmp qq4 qq15 qq10 qq5) => have qq19 := (Tropic.Mag.weak _ _ _ _ _ _
                 (@Tropic.spot_intro qq4 _ 0 qq10 11 rfl rfl) _ _ qq12 qq14 qq18 (Tropic.Mag.twoMark qq4 (Scale.R.val q)) :); have qq21 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq4 _ 0 qq10 11 rfl rfl) _
                 (Tropic.Mag.plus _ _ _ _ qq20 _ qq19) (@Tropic.checked qq4 _ _ 11 rfl rfl) :); have qq22 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 4 _ 11 rfl rfl) _ _ qq12 (And.left a)
                 (Tropic.Step.cmp_z _ _ _ _ qq6) qq21 :); have qq23 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq12 _ _ (@Tropic.spot_intro qq4 _ 4 _ 11 rfl rfl) qq6 qq9 _ qq22 (@Tropic.checked qq4 _ _ 11 rfl rfl) :);
                 (Tropic.Mag.finish _ _ qq23 :) :); have qq27 := (Tropic.Mag.weak _ _ _ qq15 _ _ qq25 _ _ qq26 (Tropic.Step.cost_ub _ _ qq24) qq18 (Tropic.Mag.twoMark qq4 (Scale.R.val q)) :);
                 have qq37 := (Tropic.Mag.plus _ _ _ _ qq27 _ qq36 :); have qq38 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq4 _ 0 _ 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq20 _ qq37) (@Tropic.checked qq4 _ _ 11 rfl rfl) :);
                 have qq40 := (Tropic.Mag.weak _ _ _ _ _ _ qq39 _ _ qq12 (And.left a) (Tropic.Step.cmp_z _ _ _ _ qq6) qq38 :); have qq41 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 1 qq5 11 rfl rfl) _ _
                 (@Tropic.spot_intro qq4 _ 4 _ 11 rfl rfl) qq6 qq9 _ qq40 (@Tropic.checked qq4 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ qq41 :)
               have qq47 := Tropic.Mag.ofUnit _ _ (Scale.R.val p) _ qq13
               have qq48 := Tropic.checked qq4 ({ base := 11, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq10) (Tropic.fork qq4 1 (fun h => qq5) fun h => Scale.v T)) (Tropic.fork qq4 4 (Tropic.fork qq4 3 (fun h => Scale.R.val q)
                 fun h => Scale.R.val p) (Tropic.fork qq4 5 (fun h => 2) fun h => Tropic.Op.sub qq4 2 (Scale.v T))) }) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 11 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))) 11 rfl rfl
               have qq58 := Tropic.spot_intro qq4 ({ base := 11, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq10) (Tropic.fork qq4 1 (fun h => qq5) fun h => Scale.v T)) (Tropic.fork qq4 4 (Tropic.fork qq4 3 (fun h =>
                 Scale.R.val q) fun h => Scale.R.val p) (Tropic.fork qq4 5 (fun h => 2) fun h => Tropic.Op.sub qq4 2 (Scale.v T))) }) 3 (Scale.R.val q) 11 rfl rfl
               have qq59 := Tropic.checked qq4 ({ base := 11, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq10) (Tropic.fork qq4 1 (fun h => qq5) fun h => Scale.v T)) (Tropic.fork qq4 4 (Tropic.fork qq4 3 (fun h => Scale.R.val q)
                 fun h => Scale.R.val p) (Tropic.fork qq4 5 (fun h => 2) fun h => Tropic.Op.sub qq4 2 (Scale.v T))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
               have qq61 := fun (qq1 : ¬(Grow (Scale.R.val q) (Scale.R.val p) 1 ∧ Grow (Scale.R.val p) (Scale.R.val q) 1)) => have qq44 := (fun (qq2 : Tropic.Cmp qq4 (Scale.R.val p) (Scale.R.val q) qq5) => have qq43 := (@And.intro (Grow
                 (Scale.R.val q) (Scale.R.val p) 1) (Grow (Scale.R.val p) (Scale.R.val q) 1) (Classical.byContradiction qq42) qq2 :); (qq1 qq43 :) :); have qq52 := (fun (qq45 : Tropic.Cmp qq4 qq15 qq10 qq5) =>
                 have qq46 := (Tropic.Mag.weak _ _ _ _ _ _ qq25 _ _ qq12 qq45 qq18 (Tropic.Mag.twoMark qq4 (Scale.R.val p)) :); have qq49 := (Tropic.Mag.forceMark _ _ _ _ _ qq25 _ (Tropic.Mag.plus _ _ _ _ qq47 _ qq46) qq48 :);
                 have qq50 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 3 _ 11 rfl rfl) _ _ qq12 (And.left b) (Tropic.Step.cmp_z _ _ _ _ qq44) qq49 :); have qq51 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq12 _ _
                 (@Tropic.spot_intro qq4 _ 3 _ 11 rfl rfl) qq44 qq9 _ qq50 (@Tropic.checked qq4 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ qq51 :) :); have qq53 := (Tropic.Mag.weak _ _ _ qq15 _ _ qq25 _ _ qq26
                 (Tropic.Step.cost_ub _ _ qq52) qq18 (Tropic.Mag.twoMark qq4 (Scale.R.val p)) :); have qq54 := (Tropic.Mag.plus _ _ _ _ qq53 _ (@Tropic.Mag.weak qq4 _ _ _ _ _ qq26 qq5 _ qq12 (@And.right _ _ a)
                 (Tropic.Step.cmp_link _ qq15 _ _ qq35 qq9) (@Tropic.Mag.rootMark qq4 _)) :); have qq55 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ qq13) _ qq54 :); have qq56 := (Tropic.Mag.forceMark _ _ _ _ _ qq25 _ qq55
                 (@Tropic.checked qq4 _ _ 11 rfl rfl) :); have qq57 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 3 _ 11 rfl rfl) _ _ qq12 (And.left b) (Tropic.Step.cmp_z _ _ _ _ qq44) qq56 :);
                 have qq60 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq12 _ _ qq58 qq44 qq9 _ qq57 qq59 :); (Tropic.Mag.finish _ _ qq60 :)
               exact Classical.byContradiction qq61),by (set_option backward.isDefEq.respectTransparency false in
                                                         have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let qq4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                                         let qq5 := Tropic.Step.one qq4
                                                         let qq9 := Tropic.Step.cost qq4 (Scale.v T)
                                                         have qq10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                         have qq11 := Tropic.spot_intro qq4 ({ base := 11, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq9) (Tropic.fork qq4 1 (fun h => qq5) fun h => Scale.v T)) (Tropic.fork qq4 3
                                                           (fun h => L) (Tropic.fork qq4 4 (fun h => 2) fun h => Tropic.Op.sub qq4 2 (Scale.v T))) }) 1 qq5 11 rfl rfl
                                                         have qq12 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ qq11)
                                                         let qq14 := Tropic.Step.two qq4
                                                         have qq17 := fun (qq15 : Tropic.Good qq4 false false qq9) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq15)
                                                         have qq19 := Tropic.Mag.ofUnit qq4 ({ base := 11, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq9) (Tropic.fork qq4 1 (fun h => qq5) fun h => Scale.v T)) (Tropic.fork qq4 3
                                                           (fun h => L) (Tropic.fork qq4 4 (fun h => 2) fun h => Tropic.Op.sub qq4 2 (Scale.v T))) }) (Scale.R.val p) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) qq12
                                                         have qq24 := Tropic.spot_intro qq4 ({ base := 11, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq9) (Tropic.fork qq4 1 (fun h => qq5) fun h => Scale.v T)) (Tropic.fork qq4 3
                                                           (fun h => L) (Tropic.fork qq4 4 (fun h => 2) fun h => Tropic.Op.sub qq4 2 (Scale.v T))) }) 0 qq9 11 rfl rfl
                                                         have qq25 := Tropic.spot_intro qq4 ({ base := 11, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq9) (Tropic.fork qq4 1 (fun h => qq5) fun h => Scale.v T)) (Tropic.fork qq4 3
                                                           (fun h => L) (Tropic.fork qq4 4 (fun h => 2) fun h => Tropic.Op.sub qq4 2 (Scale.v T))) }) 2 (Scale.v T) 11 rfl rfl
                                                         have qq28 := Tropic.Lin.ofZero _ _ true qq5 _ (@Tropic.Lin.rzPlus qq4 _ _ (@Tropic.Lin.rscale qq4 _ _ _ (@Tropic.spot_intro qq4 _ 4 _ 11 rfl rfl) qq5 _ qq11 1 2
                                                           (@Tropic.Op.castRow qq4 2)) _ (@Tropic.Lin.radd qq4 _ _ _ (@Tropic.spot_intro qq4 _ 5 _ 11 rfl rfl) _ _ qq25 _ _ (@Tropic.spot_intro qq4 _ 4 _ 11 rfl rfl)
                                                           (@Tropic.Op.subRow qq4 _ _)))
                                                         have qq29 := Tropic.spot_intro qq4 ({ base := 11, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq9) (Tropic.fork qq4 1 (fun h => qq5) fun h => Scale.v T)) (Tropic.fork qq4 3
                                                           (fun h => L) (Tropic.fork qq4 4 (fun h => 2) fun h => Tropic.Op.sub qq4 2 (Scale.v T))) }) 5 (Tropic.Op.sub qq4 2 (Scale.v T)) 11 rfl rfl
                                                         have qq30 := @Iff.mp _ (Tropic.Good qq4 true true (Tropic.Op.sub qq4 2 (Scale.v T))) (Tropic.Op.leSub qq4 2 (Scale.v T)) (Scale.two_le T)
                                                         have qq33 := fun (qq27 : ¬Tropic.Promo qq4 true qq5 (Scale.v T)) => have qq31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                           (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq25 qq27) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ qq5 _ _ _ qq29 qq30) :);
                                                           (Tropic.Lin.finish qq4 ({ base := 11, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq9) (Tropic.fork qq4 1 (fun h => qq5) fun h => Scale.v T)) (Tropic.fork qq4 3 (fun h =>
                                                              L) (Tropic.fork qq4 4 (fun h => 2) fun h => Tropic.Op.sub qq4 2 (Scale.v T))) }) true qq5 true (Tropic.Pack.spot (Nat.pow 11 1)) qq11 (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ qq28 _ qq31) 1 (@Tropic.checked qq4 _ _ 11 rfl rfl)
                                                              (Tropic.Step.pos_one qq4) :)
                                                         have qq34 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq33)
                                                         have qq38 := Tropic.spot_intro qq4 ({ base := 11, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq9) (Tropic.fork qq4 1 (fun h => qq5) fun h => Scale.v T)) (Tropic.fork qq4 3
                                                           (fun h => L) (Tropic.fork qq4 4 (fun h => 2) fun h => Tropic.Op.sub qq4 2 (Scale.v T))) }) 3 L 11 rfl rfl
                                                         have qq41 := fun (qq1 : ¬(0 ≤ L ∧ Grow (Scale.R.val p) L 1)) => have qq7 := (fun (qq2 : Tropic.Cmp qq4 (Scale.R.val p) L qq5) => have qq6 := (@And.intro _ (Grow (Scale.R.val p) L 1)
                                                           (And.left m) qq2 :); (qq1 qq6 :) :); have qq8 := (Tropic.Step.cmp_link qq4 (Scale.v T) L qq5 (And.right m) (Tropic.Step.cmp_z _ _ _ _ qq7) :); have qq23 := (fun
                                                           (qq13 : Tropic.Cmp qq4 qq14 qq9 qq5) => have qq18 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 0 qq9 11 rfl rfl) _ _ qq11 qq13 qq17 (Tropic.Mag.twoMark qq4
                                                           (Scale.R.val p)) :); have qq20 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq4 _ 0 qq9 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq19 _ qq18)
                                                           (@Tropic.checked qq4 _ _ 11 rfl rfl) :); have qq21 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 3 L 11 rfl rfl) _ _ qq11 (And.right m)
                                                           (Tropic.Step.cmp_z _ _ _ _ qq7) qq20 :); have qq22 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq11 _ _ (@Tropic.spot_intro qq4 _ 3 L 11 rfl rfl) qq7 qq8 _ qq21
                                                           (@Tropic.checked qq4 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ qq22 :) :); have qq26 := (Tropic.Mag.weak _ _ _ qq14 _ _ qq24 _ _ qq25 (Tropic.Step.cost_ub _ _ qq23) qq17
                                                           (Tropic.Mag.twoMark qq4 (Scale.R.val p)) :); have qq35 := (Tropic.Mag.weak _ _ _ _ _ _ qq25 _ _ qq11 (And.right a) (Tropic.Step.cmp_link _ qq14 _ _ qq34 qq8)
                                                           (Tropic.Mag.rootMark qq4 (Scale.R.val p)) :); have qq36 := (Tropic.Mag.plus _ _ _ _ qq26 _ qq35 :); have qq37 := (Tropic.Mag.forceMark _ _ _ _ _
                                                           (@Tropic.spot_intro qq4 _ 0 _ 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq19 _ qq36) (@Tropic.checked qq4 _ _ 11 rfl rfl) :); have qq39 := (Tropic.Mag.weak _ _ _ _ _ _ qq38 _ _ qq11
                                                           (And.right m) (Tropic.Step.cmp_z _ _ _ _ qq7) qq37 :); have qq40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) _ _
                                                           (@Tropic.spot_intro _ _ 3 L 11 rfl rfl) qq7 qq8 _ qq39 (@Tropic.checked qq4 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ qq40 :)
                                                         exact Classical.byContradiction qq41),fun x y => ∃ j, lit X j = x ∧ lit Y j = y,?_,?_,?_,?_⟩,
    fun j t => ⟨(j,t),rfl,rfl⟩⟩
  · exact ⟨(i,min j.lo k.lo),x.low (min_le_left ..),y.low (min_le_right ..)⟩
  · let t := max j.hi k.hi + 1
    exact ⟨(i,t),x.high (show j.hi < t by unfold t; (set_option backward.isDefEq.respectTransparency false in
                                                     let qq2 := max (Grain.hi j) (Grain.hi k) + 1
                                                     have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let qq4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                                     let qq5 := Tropic.Step.one qq4
                                                     have qq6 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => Tropic.Op.sub qq4 (max (Grain.hi j) (Grain.hi k)) (Grain.hi j)) (Tropic.fork qq4 1
                                                                                            (fun h => Grain.hi j) fun h => max (Grain.hi j) (Grain.hi k))) (Tropic.fork qq4 3 (fun h => qq5) (Tropic.fork qq4 4 (fun h => qq2) fun h =>
                                                       Tropic.Op.sub qq4 qq2 (Grain.hi j))) }) 2 (max (Grain.hi j) (Grain.hi k)) 13 rfl rfl
                                                     have qq7 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => Tropic.Op.sub qq4 (max (Grain.hi j) (Grain.hi k)) (Grain.hi j)) (Tropic.fork qq4 1
                                                                                            (fun h => Grain.hi j) fun h => max (Grain.hi j) (Grain.hi k))) (Tropic.fork qq4 3 (fun h => qq5) (Tropic.fork qq4 4 (fun h => qq2) fun h =>
                                                       Tropic.Op.sub qq4 qq2 (Grain.hi j))) }) 3 qq5 13 rfl rfl
                                                     have qq8 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => Tropic.Op.sub qq4 (max (Grain.hi j) (Grain.hi k)) (Grain.hi j)) (Tropic.fork qq4 1
                                                                                            (fun h => Grain.hi j) fun h => max (Grain.hi j) (Grain.hi k))) (Tropic.fork qq4 3 (fun h => qq5) (Tropic.fork qq4 4 (fun h => qq2) fun h =>
                                                       Tropic.Op.sub qq4 qq2 (Grain.hi j))) }) 4 qq2 13 rfl rfl
                                                     have qq9 := Tropic.Lin.radd _ _ _ _ qq6 _ _ qq7 _ _ qq8 (@Eq.refl (NSA.Obj.El (fixed ℝ)) qq2)
                                                     have qq10 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro qq4 _ 5 _ 13 rfl rfl) _ _ (@Tropic.spot_intro qq4 _ 1 _ 13 rfl rfl) _ _ qq8 (Tropic.Op.subRow qq4 qq2 (Grain.hi j))
                                                     have qq11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq9) _ qq10
                                                     have qq12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) _ _
                                                       (@Tropic.spot_intro _ _ 2 _ 13 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ qq11
                                                     have qq17 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => Tropic.Op.sub qq4 (max (Grain.hi j) (Grain.hi k)) (Grain.hi j)) (Tropic.fork qq4 1
                                                                                             (fun h => Grain.hi j) fun h => max (Grain.hi j) (Grain.hi k))) (Tropic.fork qq4 3 (fun h => qq5) (Tropic.fork qq4 4 (fun h => qq2) fun h =>
                                                       Tropic.Op.sub qq4 qq2 (Grain.hi j))) }) 5 (Tropic.Op.sub qq4 qq2 (Grain.hi j)) 13 rfl rfl
                                                     have qq18 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => Tropic.Op.sub qq4 (max (Grain.hi j) (Grain.hi k)) (Grain.hi j)) (Tropic.fork qq4 1
                                                                                             (fun h => Grain.hi j) fun h => max (Grain.hi j) (Grain.hi k))) (Tropic.fork qq4 3 (fun h => qq5) (Tropic.fork qq4 4 (fun h => qq2) fun h =>
                                                       Tropic.Op.sub qq4 qq2 (Grain.hi j))) }) 0 (Tropic.Op.sub qq4 (max (Grain.hi j) (Grain.hi k)) (Grain.hi j)) 13 rfl rfl
                                                     have qq19 := Tropic.Lin.ofGood _ _ true qq5 false _ _ qq18 (Tropic.Op.maxX qq4 (Grain.hi j) (Grain.hi k))
                                                     have qq23 := fun (qq1 : ¬Grain.hi j < qq2) => have qq15 := (fun (qq13 : ¬Tropic.Op.le qq4 qq2 (Grain.hi j)) => qq1 (@Iff.mpr _ _ (@Tropic.Op.ltNot qq4 _ qq2) qq13) :);
                                                       have qq16 := (@Iff.mp _ (Tropic.Good qq4 true true (Tropic.Op.sub qq4 qq2 (Grain.hi j))) (Tropic.Op.leSub qq4 qq2 (Grain.hi j)) (Classical.byContradiction qq15) :);
                                                       have qq20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 0)) qq19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofGood _ _ _ qq5 _ _ _ qq17 qq16) :);
                                                       have qq21 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq5 _ qq12) _ qq20 :);
                                                       (Tropic.Lin.finish qq4 ({ base := 13, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => Tropic.Op.sub qq4 (max (Grain.hi j) (Grain.hi k)) (Grain.hi j)) (Tropic.fork qq4 1 (fun h =>
                                                                                   Grain.hi j) fun h => max (Grain.hi j) (Grain.hi k))) (Tropic.fork qq4 3 (fun h => qq5) (Tropic.fork qq4 4 (fun h => qq2) fun h => Tropic.Op.sub qq4 qq2
                                                          (Grain.hi j))) }) true qq5 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                          (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) qq21 0 (@Tropic.checked qq4 _ _ 13 rfl rfl) (Tropic.Step.pos_one qq4) :)
                                                     exact Classical.byContradiction qq23)),y.high (show k.hi < t by unfold t; (set_option backward.isDefEq.respectTransparency false in
                                                                                                                                let qq2 := max (Grain.hi j) (Grain.hi k) + 1
                                                                                                                                have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                                let qq4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                                                                                                                let qq5 := Tropic.Step.one qq4
                                                                                                                                have qq6 := Tropic.spot_intro qq4
                                                                                                                                  ({ base := 13, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => Tropic.Op.sub qq4 (max (Grain.hi j)
                                                                                                                                       (Grain.hi k)) (Grain.hi k)) (Tropic.fork qq4 1 (fun h => Grain.hi k) fun h => max (Grain.hi j)
                                                                                                                                       (Grain.hi k))) (Tropic.fork qq4 3 (fun h => qq5) (Tropic.fork qq4 4 (fun h => qq2) fun h =>
                                                                                                                                  Tropic.Op.sub qq4 qq2 (Grain.hi k))) }) 2 (max (Grain.hi j) (Grain.hi k)) 13 rfl rfl
                                                                                                                                have qq7 := Tropic.spot_intro qq4
                                                                                                                                  ({ base := 13, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => Tropic.Op.sub qq4 (max (Grain.hi j)
                                                                                                                                       (Grain.hi k)) (Grain.hi k)) (Tropic.fork qq4 1 (fun h => Grain.hi k) fun h => max (Grain.hi j)
                                                                                                                                       (Grain.hi k))) (Tropic.fork qq4 3 (fun h => qq5) (Tropic.fork qq4 4 (fun h => qq2) fun h =>
                                                                                                                                  Tropic.Op.sub qq4 qq2 (Grain.hi k))) }) 3 qq5 13 rfl rfl
                                                                                                                                have qq8 := Tropic.spot_intro qq4
                                                                                                                                  ({ base := 13, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => Tropic.Op.sub qq4 (max (Grain.hi j)
                                                                                                                                       (Grain.hi k)) (Grain.hi k)) (Tropic.fork qq4 1 (fun h => Grain.hi k) fun h => max (Grain.hi j)
                                                                                                                                       (Grain.hi k))) (Tropic.fork qq4 3 (fun h => qq5) (Tropic.fork qq4 4 (fun h => qq2) fun h =>
                                                                                                                                  Tropic.Op.sub qq4 qq2 (Grain.hi k))) }) 4 qq2 13 rfl rfl
                                                                                                                                have qq9 := Tropic.Lin.radd _ _ _ _ qq6 _ _ qq7 _ _ qq8 (@Eq.refl (NSA.Obj.El (fixed ℝ)) qq2)
                                                                                                                                have qq10 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro qq4 _ 5 _ 13 rfl rfl) _ _
                                                                                                                                  (@Tropic.spot_intro qq4 _ 1 _ 13 rfl rfl) _ _ qq8 (Tropic.Op.subRow qq4 qq2 (Grain.hi k))
                                                                                                                                have qq11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq9) _ qq10
                                                                                                                                have qq12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _
                                                                                                                                  (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) _ _
                                                                                                                                  (@Tropic.spot_intro _ _ 2 _ 13 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ qq11
                                                                                                                                have qq17 := Tropic.spot_intro qq4
                                                                                                                                  ({ base := 13, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => Tropic.Op.sub qq4 (max (Grain.hi j)
                                                                                                                                       (Grain.hi k)) (Grain.hi k)) (Tropic.fork qq4 1 (fun h => Grain.hi k) fun h => max (Grain.hi j)
                                                                                                                                       (Grain.hi k))) (Tropic.fork qq4 3 (fun h => qq5) (Tropic.fork qq4 4 (fun h => qq2) fun h =>
                                                                                                                                  Tropic.Op.sub qq4 qq2 (Grain.hi k))) }) 5 (Tropic.Op.sub qq4 qq2 (Grain.hi k)) 13 rfl rfl
                                                                                                                                have qq18 := Tropic.spot_intro qq4
                                                                                                                                  ({ base := 13, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => Tropic.Op.sub qq4 (max (Grain.hi j)
                                                                                                                                       (Grain.hi k)) (Grain.hi k)) (Tropic.fork qq4 1 (fun h => Grain.hi k) fun h => max (Grain.hi j)
                                                                                                                                       (Grain.hi k))) (Tropic.fork qq4 3 (fun h => qq5) (Tropic.fork qq4 4 (fun h => qq2) fun h =>
                                                                                                                                  Tropic.Op.sub qq4 qq2 (Grain.hi k))) }) 0 (Tropic.Op.sub qq4 (max (Grain.hi j) (Grain.hi k))
                                                                                                                                  (Grain.hi k)) 13 rfl rfl
                                                                                                                                have qq19 := Tropic.Lin.ofGood _ _ true qq5 false _ _ qq18 (Tropic.Op.maxY qq4 (Grain.hi j) (Grain.hi k))
                                                                                                                                have qq23 := fun (qq1 : ¬Grain.hi k < qq2) => have qq15 := (fun (qq13 : ¬Tropic.Op.le qq4 qq2 (Grain.hi k)) =>
                                                                                                                                  qq1 (@Iff.mpr _ _ (@Tropic.Op.ltNot qq4 _ qq2) qq13) :); have qq16 := (@Iff.mp _ (Tropic.Good qq4 true true
                                                                                                                                  (Tropic.Op.sub qq4 qq2 (Grain.hi k))) (Tropic.Op.leSub qq4 qq2 (Grain.hi k))
                                                                                                                                  (Classical.byContradiction qq15) :); have qq20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                                                                                  (Nat.pow 13 0)) qq19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))
                                                                                                                                  (Tropic.Lin.ofGood _ _ _ qq5 _ _ _ qq17 qq16) :); have qq21 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                                                  (Tropic.Lin.ofZero _ _ true qq5 _ qq12) _ qq20 :);
                                                                                                                                  (Tropic.Lin.finish qq4 ({ base := 13, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => Tropic.Op.sub qq4 (max (Grain.hi j) (Grain.hi k)) (Grain.hi k)) (Tropic.fork qq4 1 (fun h => Grain.hi k) fun h => max (Grain.hi j) (Grain.hi k))) (Tropic.fork qq4 3
                                                                                                                                     (fun h => qq5) (Tropic.fork qq4 4 (fun h => qq2) fun h => Tropic.Op.sub qq4 qq2
                                                                                                                                     (Grain.hi k))) }) true qq5 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl)
                                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                     (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))
                                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus
                                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 13 5))))) qq21 0 (@Tropic.checked qq4 _ _ 13 rfl rfl)
                                                                                                                                     (Tropic.Step.pos_one qq4) :)
                                                                                                                                exact Classical.byContradiction qq23))⟩
  · rintro _ _ ⟨z,rfl,rfl⟩
    have h := h.len z; unfold litLen at h; (set_option backward.isDefEq.respectTransparency false in
                                            have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let qq4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                            let qq5 := Tropic.Step.one qq4
                                            let qq8 := Tropic.Step.cost qq4 (Scale.R.val p)
                                            have qq9 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq8) fun h => qq5) (Tropic.fork qq4 2 (fun h => Scale.R.val p) fun h => max (Scale.R.val
                                              (Sub.dim (lit Y z) / dim W) - L * Scale.R.val (Sub.dim (lit X z) / dim V)) 0) }) 1 qq5 7 rfl rfl
                                            have qq10 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ qq9)
                                            let qq12 := Tropic.Step.two qq4
                                            have qq15 := fun (qq13 : Tropic.Good qq4 false false qq8) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq13)
                                            have qq17 := Tropic.Mag.ofUnit qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq8) fun h => qq5) (Tropic.fork qq4 2 (fun h => Scale.R.val p) fun h => max (Scale.R.val
                                              (Sub.dim (lit Y z) / dim W) - L * Scale.R.val (Sub.dim (lit X z) / dim V)) 0) }) (Scale.v T) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) qq10
                                            have qq22 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq8) fun h => qq5) (Tropic.fork qq4 2 (fun h => Scale.R.val p) fun h => max (Scale.R.val
                                              (Sub.dim (lit Y z) / dim W) - L * Scale.R.val (Sub.dim (lit X z) / dim V)) 0) }) 0 qq8 7 rfl rfl
                                            have qq23 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq8) fun h => qq5) (Tropic.fork qq4 2 (fun h => Scale.R.val p) fun h => max (Scale.R.val
                                              (Sub.dim (lit Y z) / dim W) - L * Scale.R.val (Sub.dim (lit X z) / dim V)) 0) }) 2 (Scale.R.val p) 7 rfl rfl
                                            have qq27 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq8) fun h => qq5) (Tropic.fork qq4 2 (fun h => Scale.R.val p) fun h => max (Scale.R.val
                                              (Sub.dim (lit Y z) / dim W) - L * Scale.R.val (Sub.dim (lit X z) / dim V)) 0) }) 3 (max (Scale.R.val (Sub.dim (lit Y z) / dim W) - L * Scale.R.val (Sub.dim (lit X z) / dim V)) 0) 7 rfl rfl
                                            have qq28 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v T) qq5 (max (Scale.R.val (Sub.dim (lit Y z) / dim W) - L * Scale.R.val (Sub.dim (lit X z) / dim V)) 0)) (@Iff.refl _) h
                                            have qq30 := Tropic.checked qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq8) fun h => qq5) (Tropic.fork qq4 2 (fun h => Scale.R.val p) fun h => max (Scale.R.val
                                              (Sub.dim (lit Y z) / dim W) - L * Scale.R.val (Sub.dim (lit X z) / dim V)) 0) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 7 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                            have qq32 := fun (qq1 : ¬AlmostLE (Scale.R.val p) (Scale.R.val (Sub.dim (lit Y z) / dim W)) (L * Scale.R.val (Sub.dim (lit X z) / dim V))) => have qq6 := (fun (qq2 : ¬Tropic.Cmp qq4
                                              (Scale.R.val p) qq5 (max (Scale.R.val (Sub.dim (lit Y z) / dim W) - L * Scale.R.val (Sub.dim (lit X z) / dim V)) 0)) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq2) :);
                                              have qq7 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq6) (@Tropic.Step.cmp_z qq4 _ qq5 _ (@Iff.mp _ _ (@Iff.refl _) h)) :); have qq21 := (fun
                                              (qq11 : Tropic.Cmp qq4 qq12 qq8 qq5) => have qq16 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 0 qq8 7 rfl rfl) _ _ qq9 qq11 qq15 (Tropic.Mag.twoMark qq4 (Scale.v T)) :);
                                              have qq18 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq4 _ 0 qq8 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq17 _ qq16) (@Tropic.checked qq4 _ _ 7 rfl rfl) :);
                                              have qq19 := (Tropic.Mag.weak _ _ _ _ _ _ qq9 _ _ (@Tropic.spot_intro qq4 _ 3 _ 7 rfl rfl) (Classical.byContradiction qq6) (@Tropic.Step.cmp_z qq4 _ qq5 _ (@Iff.mp _ _ (@Iff.refl _) h)) qq18 :);
                                              have qq20 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 3 _ 7 rfl rfl) _ _ qq9 (@Iff.mp _ _ (@Iff.refl _) h) qq7 _ qq19 (@Tropic.checked qq4 _ _ 7 rfl rfl) :);
                                              (Tropic.Mag.finish _ _ qq20 :) :); have qq24 := (Tropic.Mag.weak _ _ _ qq12 _ _ qq22 _ _ qq23 (Tropic.Step.cost_ub _ _ qq21) qq15 (Tropic.Mag.twoMark qq4 (Scale.v T)) :);
                                              have qq25 := (Tropic.Mag.plus _ _ _ _ qq24 _ (@Tropic.Mag.weak qq4 _ _ _ _ _ qq23 qq5 _ qq9 (@And.left _ _ a) (@Tropic.Step.cmp_link qq4 qq12 qq8 _ (Tropic.Step.cost_ub _ _ qq21) qq15)
                                              (@Tropic.Mag.rootMark qq4 _)) :); have qq26 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq4 _ 0 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq17 _ qq25)
                                              (@Tropic.checked qq4 _ _ 7 rfl rfl) :); have qq29 := (Tropic.Mag.weak _ _ _ _ _ _ qq9 _ _ qq27 (Classical.byContradiction qq6) (Tropic.Step.cmp_z _ _ _ _ qq28) qq26 :);
                                              have qq31 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq27 _ _ qq9 qq28 qq7 _ qq29 qq30 :); (Tropic.Mag.finish _ _ qq31 :)
                                            exact Classical.byContradiction qq32)
  · rintro _ _ _ _ _ _ _ _ _ _ ⟨d,rfl,rfl⟩ ⟨e,rfl,rfl⟩ ⟨f,rfl,rfl⟩ ⟨g,rfl,rfl⟩ ⟨r,rfl,rfl⟩ s
    have h := h.good d e f g r (by unfold litBad; (set_option backward.isDefEq.respectTransparency false in
                                                   let qq2 := Scale.R.val (bad (lit X d) (lit X e) (lit X f) (lit X g) (lit X r) / dim V)
                                                   have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                                   let qq6 := Tropic.Step.one qq5
                                                   have qq8 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.R.val p) qq6 qq2) (@Iff.refl _) s
                                                   let qq10 := Tropic.Step.cost qq5 (Scale.v T)
                                                   have qq11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   have qq12 := Tropic.spot_intro qq5 ({ base := 11, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => qq10) (Tropic.fork qq5 1 (fun h => qq6) fun h => Scale.v T)) (Tropic.fork qq5 3
                                                     (fun h => qq2) (Tropic.fork qq5 4 (fun h => 2) fun h => Tropic.Op.sub qq5 2 (Scale.v T))) }) 1 qq6 11 rfl rfl
                                                   have qq13 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ qq12)
                                                   let qq15 := Tropic.Step.two qq5
                                                   have qq18 := fun (qq16 : Tropic.Good qq5 false false qq10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq16)
                                                   have qq20 := Tropic.Mag.ofUnit qq5 ({ base := 11, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => qq10) (Tropic.fork qq5 1 (fun h => qq6) fun h => Scale.v T)) (Tropic.fork qq5 3
                                                     (fun h => qq2) (Tropic.fork qq5 4 (fun h => 2) fun h => Tropic.Op.sub qq5 2 (Scale.v T))) }) (Scale.R.val p) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) qq13
                                                   have qq25 := Tropic.spot_intro qq5 ({ base := 11, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => qq10) (Tropic.fork qq5 1 (fun h => qq6) fun h => Scale.v T)) (Tropic.fork qq5 3
                                                     (fun h => qq2) (Tropic.fork qq5 4 (fun h => 2) fun h => Tropic.Op.sub qq5 2 (Scale.v T))) }) 0 qq10 11 rfl rfl
                                                   have qq26 := Tropic.spot_intro qq5 ({ base := 11, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => qq10) (Tropic.fork qq5 1 (fun h => qq6) fun h => Scale.v T)) (Tropic.fork qq5 3
                                                     (fun h => qq2) (Tropic.fork qq5 4 (fun h => 2) fun h => Tropic.Op.sub qq5 2 (Scale.v T))) }) 2 (Scale.v T) 11 rfl rfl
                                                   have qq29 := Tropic.Lin.ofZero _ _ true qq6 _ (@Tropic.Lin.rzPlus qq5 _ _ (@Tropic.Lin.rscale qq5 _ _ _ (@Tropic.spot_intro qq5 _ 4 _ 11 rfl rfl) qq6 _ qq12 1 2
                                                     (@Tropic.Op.castRow qq5 2)) _ (@Tropic.Lin.radd qq5 _ _ _ (@Tropic.spot_intro qq5 _ 5 _ 11 rfl rfl) _ _ qq26 _ _ (@Tropic.spot_intro qq5 _ 4 _ 11 rfl rfl) (@Tropic.Op.subRow qq5 _ _)))
                                                   have qq30 := Tropic.spot_intro qq5 ({ base := 11, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => qq10) (Tropic.fork qq5 1 (fun h => qq6) fun h => Scale.v T)) (Tropic.fork qq5 3
                                                     (fun h => qq2) (Tropic.fork qq5 4 (fun h => 2) fun h => Tropic.Op.sub qq5 2 (Scale.v T))) }) 5 (Tropic.Op.sub qq5 2 (Scale.v T)) 11 rfl rfl
                                                   have qq31 := @Iff.mp _ (Tropic.Good qq5 true true (Tropic.Op.sub qq5 2 (Scale.v T))) (Tropic.Op.leSub qq5 2 (Scale.v T)) (Scale.two_le T)
                                                   have qq34 := fun (qq28 : ¬Tropic.Promo qq5 true qq6 (Scale.v T)) => have qq32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq26 qq28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ qq6 _ _ _ qq30 qq31) :);
                                                     (Tropic.Lin.finish qq5 ({ base := 11, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => qq10) (Tropic.fork qq5 1 (fun h => qq6) fun h => Scale.v T)) (Tropic.fork qq5 3 (fun h => qq2)
                                                        (Tropic.fork qq5 4 (fun h => 2) fun h => Tropic.Op.sub qq5 2 (Scale.v T))) }) true qq6 true (Tropic.Pack.spot (Nat.pow 11 1)) qq12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ qq29 _ qq32) 1 (@Tropic.checked qq5 _ _ 11 rfl rfl) (Tropic.Step.pos_one qq5) :)
                                                   have qq35 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq34)
                                                   have qq36 := Tropic.Step.cmp_link _ qq15 _ _ qq35 (Tropic.Step.cmp_z _ _ _ _ qq8)
                                                   have qq37 := Tropic.Mag.weak _ _ _ _ _ _ qq26 _ _ qq12 (And.right a) qq36 (Tropic.Mag.rootMark qq5 (Scale.R.val p))
                                                   have qq40 := Tropic.spot_intro qq5 ({ base := 11, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => qq10) (Tropic.fork qq5 1 (fun h => qq6) fun h => Scale.v T)) (Tropic.fork qq5 3
                                                     (fun h => qq2) (Tropic.fork qq5 4 (fun h => 2) fun h => Tropic.Op.sub qq5 2 (Scale.v T))) }) 3 qq2 11 rfl rfl
                                                   have qq42 := Tropic.checked qq5 ({ base := 11, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => qq10) (Tropic.fork qq5 1 (fun h => qq6) fun h => Scale.v T)) (Tropic.fork qq5 3
                                                     (fun h => qq2) (Tropic.fork qq5 4 (fun h => 2) fun h => Tropic.Op.sub qq5 2 (Scale.v T))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                                                   have qq44 := fun (qq1 : ¬Scale.Tiny T qq2) => have qq7 := (fun (qq3 : ¬Tropic.Cmp qq5 (Scale.v T) qq6 qq2) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq3) :);
                                                     have qq9 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq7) (Tropic.Step.cmp_z _ _ _ _ qq8) :); have qq24 := (fun (qq14 : Tropic.Cmp qq5 qq15 qq10 qq6) =>
                                                     have qq19 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq5 _ 0 qq10 11 rfl rfl) _ _ qq12 qq14 qq18 (Tropic.Mag.twoMark qq5 (Scale.R.val p)) :);
                                                     have qq21 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq5 _ 0 qq10 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq20 _ qq19) (@Tropic.checked qq5 _ _ 11 rfl rfl) :);
                                                     have qq22 := (Tropic.Mag.weak _ _ _ _ _ _ qq12 _ _ (@Tropic.spot_intro qq5 _ 3 qq2 11 rfl rfl) (Classical.byContradiction qq7) (Tropic.Step.cmp_z _ _ _ _ qq8) qq21 :);
                                                     have qq23 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq5 _ 3 qq2 11 rfl rfl) _ _ qq12 qq8 qq9 _ qq22 (@Tropic.checked qq5 _ _ 11 rfl rfl) :);
                                                     (Tropic.Mag.finish _ _ qq23 :) :); have qq27 := (Tropic.Mag.weak _ _ _ qq15 _ _ qq25 _ _ qq26 (Tropic.Step.cost_ub _ _ qq24) qq18 (Tropic.Mag.twoMark qq5 (Scale.R.val p)) :);
                                                     have qq38 := (Tropic.Mag.plus _ _ _ _ qq27 _ qq37 :); have qq39 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq5 _ 0 _ 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq20 _ qq38)
                                                     (@Tropic.checked qq5 _ _ 11 rfl rfl) :); have qq41 := (Tropic.Mag.weak _ _ _ _ _ _ qq12 _ _ qq40 (Classical.byContradiction qq7) (Tropic.Step.cmp_z _ _ _ _ qq8) qq39 :);
                                                     have qq43 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq40 _ _ qq12 qq8 qq9 _ qq41 qq42 :); (Tropic.Mag.finish _ _ qq43 :)
                                                   exact Classical.byContradiction qq44))
    unfold litBad at h; (set_option backward.isDefEq.respectTransparency false in
                         let qq2 := Scale.R.val (bad (lit Y d) (lit Y e) (lit Y f) (lit Y g) (lit Y r) / dim W)
                         have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                         let qq6 := Tropic.Step.one qq5
                         have qq8 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v T) qq6 qq2) (@Iff.refl _) h
                         let qq10 := Tropic.Step.cost qq5 (Scale.R.val p)
                         have qq11 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq10) fun h => qq6) (Tropic.fork qq5 2 (fun h => Scale.R.val p) fun h => qq2) }) 1 qq6 7 rfl rfl
                         have qq12 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ qq11)
                         let qq14 := Tropic.Step.two qq5
                         have qq17 := fun (qq15 : Tropic.Good qq5 false false qq10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq15)
                         have qq19 := Tropic.Mag.ofUnit qq5 ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq10) fun h => qq6) (Tropic.fork qq5 2 (fun h => Scale.R.val p) fun h => qq2) }) (Scale.v T) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 7 1))) qq12
                         have qq24 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq10) fun h => qq6) (Tropic.fork qq5 2 (fun h => Scale.R.val p) fun h => qq2) }) 0 qq10 7 rfl rfl
                         have qq25 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq10) fun h => qq6) (Tropic.fork qq5 2 (fun h => Scale.R.val p) fun h => qq2) }) 2 (Scale.R.val p) 7 rfl rfl
                         have qq29 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq10) fun h => qq6) (Tropic.fork qq5 2 (fun h => Scale.R.val p) fun h => qq2) }) 3 qq2 7 rfl rfl
                         have qq31 := Tropic.checked qq5 ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq10) fun h => qq6) (Tropic.fork qq5 2 (fun h => Scale.R.val p) fun h => qq2) }) (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 7 1))))) 7 rfl rfl
                         have qq33 := fun (qq1 : ¬Much (Scale.R.val p) qq2 1) => have qq7 := (fun (qq3 : ¬Tropic.Cmp qq5 (Scale.R.val p) qq6 qq2) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq3) :); have qq9 := (Tropic.Step.cmp_link _ _ _ _
                           (Classical.byContradiction qq7) (Tropic.Step.cmp_z _ _ _ _ qq8) :); have qq23 := (fun (qq13 : Tropic.Cmp qq5 qq14 qq10 qq6) => have qq18 := (Tropic.Mag.weak _ _ _ _ _ _
                           (@Tropic.spot_intro qq5 _ 0 qq10 7 rfl rfl) _ _ qq11 qq13 qq17 (Tropic.Mag.twoMark qq5 (Scale.v T)) :); have qq20 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq5 _ 0 qq10 7 rfl rfl) _
                           (Tropic.Mag.plus _ _ _ _ qq19 _ qq18) (@Tropic.checked qq5 _ _ 7 rfl rfl) :); have qq21 := (Tropic.Mag.weak _ _ _ _ _ _ qq11 _ _ (@Tropic.spot_intro qq5 _ 3 qq2 7 rfl rfl) (Classical.byContradiction qq7)
                           (Tropic.Step.cmp_z _ _ _ _ qq8) qq20 :); have qq22 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq5 _ 3 qq2 7 rfl rfl) _ _ qq11 qq8 qq9 _ qq21 (@Tropic.checked qq5 _ _ 7 rfl rfl) :);
                           (Tropic.Mag.finish _ _ qq22 :) :); have qq26 := (Tropic.Mag.weak _ _ _ qq14 _ _ qq24 _ _ qq25 (Tropic.Step.cost_ub _ _ qq23) qq17 (Tropic.Mag.twoMark qq5 (Scale.v T)) :);
                           have qq27 := (Tropic.Mag.plus _ _ _ _ qq26 _ (@Tropic.Mag.weak qq5 _ _ _ _ _ qq25 qq6 _ qq11 (@And.left _ _ a) (@Tropic.Step.cmp_link qq5 qq14 qq10 _ (Tropic.Step.cost_ub _ _ qq23) qq17)
                           (@Tropic.Mag.rootMark qq5 _)) :); have qq28 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq5 _ 0 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq19 _ qq27) (@Tropic.checked qq5 _ _ 7 rfl rfl) :);
                           have qq30 := (Tropic.Mag.weak _ _ _ _ _ _ qq11 _ _ qq29 (Classical.byContradiction qq7) (Tropic.Step.cmp_z _ _ _ _ qq8) qq28 :); have qq32 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq29 _ _ qq11 qq8 qq9 _ qq30 qq31 :);
                           (Tropic.Mag.finish _ _ qq32 :)
                         exact Classical.byContradiction qq33)

end Ladder
end OAI.NumberTheory.RankCircuits.XTR.Lab
