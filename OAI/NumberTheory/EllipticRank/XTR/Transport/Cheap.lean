-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Potential

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical ledgerD V O)

open ScaleSeq


namespace Guard
variable {v} {J : NSA.Obj.{0}} {tile : J → V.Sector} {f : v.Forest tile}
variable (g : Guard v f)

def warm (a) := a ∈ Set.range f.y ∧ g.charge a ≤ 1/4

private theorem safe {d : ℕ} (le : d ≤ 5) :
    (2 : G.R)^d / 1000 ≤ 1/4 := by
  apply (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) le) (by norm_num)).trans
  norm_num

theorem move {i : f.I} (lt : f.time i < iterCap) (cheap : g.charge (f.y i) ≤ 1/1000)
    {a} (m : Move (· ∈ Set.range tile) (f.y i) 5 a) :
    g.warm a := by
  have mem {d a} (w : Move (· ∈ Set.range tile) (f.y i) d a) (le : d ≤ 5) :
      a ∈ Set.range f.y := by
    obtain ⟨u,_,e⟩ := f.step i lt _ (w.mono le)
    exact ⟨u,e⟩
  suffices ∀ d a, Move (· ∈ Set.range tile) (f.y i) d a → d ≤ 5 →
      g.charge a ≤ 2 ^ d / 1000 from
    ⟨mem m le_rfl,(this _ _ m le_rfl).trans (safe le_rfl)⟩
  intro d a h le
  induction h with
  | read => simpa using cheap
  | token ha =>
    obtain ⟨j,rfl⟩ := ha
    rw [g.root]; positivity
  | inf l r x y | sup l r x y =>
    have k := Nat.le_of_succ_le le
    have a := mem (l.inf r) le
    have b := mem (l.sup r) le
    have c := g.compare (mem l k) (mem r k) a b
      (((x k).trans (safe k)).trans_lt (by norm_num))
      (((y k).trans (safe k)).trans_lt (by norm_num))
    rw [pow_succ]
    linarith only [c,x k,y k,g.nn a,g.nn b]

theorem warm_tight {a} (w : g.warm a) : v.Tight a :=
  g.tight w.1 (w.2.trans_lt (by norm_num))

theorem warm_compare {a b} (x : g.warm a) (y : g.warm b) (m : g.warm (a ⊓ b))
    (j : g.warm (a ⊔ b)) :
    g.charge (a ⊓ b) + g.charge (a ⊔ b) ≤ g.charge a + g.charge b :=
  g.compare x.1 y.1 m.1 j.1 (x.2.trans_lt (by norm_num)) (y.2.trans_lt (by norm_num))

theorem mass_est :
    ∃ μ : f.I → G.R, Legal μ ∧ (∀ i, 0 ≤ μ i ∧ μ i ≤ 1) ∧
      ∀ i, g.charge (f.y i) ≤ 1/4 → μ i = v.mass (f.y i) := by
  obtain ⟨c,r⟩ := g.leg.approxRes
  let x i := if c i < 1 / 2 then f.y i else v.south
  have t i : v.Tight (x i) := by
    unfold x; split
    · exact g.tight (Set.mem_range_self _) (by (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1
                                                have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                let q4 := Tropic.Step.one q3
                                                let q5 := Scale.R.val (g.charge (f.y i))
                                                let q6 := ieval c i - q5
                                                have q7 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) q4 q6) (@Iff.refl _) (r i)
                                                have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                let q10 := Tropic.Op.inv q3 2
                                                let q11 : (Tropic.Basis q3) := { base := 33, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 q4 q5) fun h =>
                                                                                   q5)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => ieval c i) fun h => q10) (Tropic.fork q3 6 (fun h => 1 / 2) fun h => Tropic.Op.sub q3 (1 / 2)
                                                  (ieval c i))) }
                                                have q12 := Tropic.spot_intro q3 q11 2 (Tropic.Op.sub q3 q4 q5) 33 rfl rfl
                                                have q13 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q3 q11 3 q5 33 rfl rfl) _ _ (Tropic.spot_intro q3 q11 1 q4 33 rfl rfl) (Tropic.Op.subRow q3 q4 q5)
                                                have q14 := Tropic.spot_intro q3 q11 4 (ieval c i) 33 rfl rfl
                                                have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q11 0 q6 33 rfl rfl) _ _ (Tropic.spot_intro q3 q11 3 q5 33 rfl rfl) _ _ q14 (Tropic.Op.subRow q3 (ieval c i) q5)
                                                have q16 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.rzNeg _ _ _ q15)
                                                have q17 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q3 2)
                                                have q18 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q3 q11 5 q10 33 rfl rfl) _ _ (Tropic.spot_intro q3 q11 1 q4 33 rfl rfl) _ _ q17
                                                have q19 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q3 q4 2) (Tropic.Op.oneRow q3)
                                                have q20 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q3 q11 6 (1 / 2) 33 rfl rfl) _ _ (Tropic.spot_intro q3 q11 5 q10 33 rfl rfl) _ _ q19
                                                have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ (@Tropic.Lin.rzNeg q3 q11 _ (@Tropic.Lin.radd q3 q11 _ _ (@Tropic.spot_intro q3 q11 7 _ 33 rfl rfl) _ _ q14 _ _
                                                  (Tropic.spot_intro q3 q11 6 (1 / 2) 33 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
                                                have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q21
                                                have q23 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q22)
                                                have q32 := fun (q30 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (1 / 2) (ieval c i))) => Iff.mp (Tropic.Op.ltNot q3 (ieval c i) (1 / 2)) qi1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _)
                                                  (@Tropic.Step.sign_cover q3 _ q30))
                                                have q33 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q3 q11 7 _ 33 rfl rfl) (Classical.byContradiction q32)
                                                have q40 := fun (q38 : Tropic.Good q3 false false q10) => Tropic.Op.scalePos _ _ _ _ q17 (Tropic.Step.of_zero _ _ true q38)
                                                let q41 := Tropic.Step.two q3
                                                have q43 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q3 q11 _ (@Tropic.Lin.radd q3 q11 _ _ (@Tropic.spot_intro q3 q11 7 _ 33 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro q3 q11 6
                                                  (1 / 2) 33 rfl rfl) (@Tropic.Op.subRow q3 _ _))) 2
                                                have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q3 q11 _ (Tropic.Lin.rzNeg _ _ _ q20) 2) _ q43
                                                have q45 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q44
                                                have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q3 q11 _ (@Tropic.Lin.rzTimes q3 q11 _ q13 2) _ (@Tropic.Lin.rzTimes q3 q11 _ (Tropic.Lin.rzNeg _ _ _ q15) 2)) _ q45
                                                have q51 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 7)) (@Tropic.Lin.ofGood q3 q11 _ q4 _ _ _ (@Tropic.spot_intro q3 q11 7 _ 33 rfl rfl) (Classical.byContradiction q32)) 2
                                                have q56 := Tropic.checked q3 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))))) 33 rfl rfl
                                                have q58 := fun (q1 : ¬g.charge (f.y i) < 1) => have q26 := (fun (q24 : ¬Tropic.Op.le q3 q4 q5) => q1 (@Iff.mpr _ _ (@RTrop.lt G _ _) (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 q5 q4) q24)) :);
                                                  have q27 := (@Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 q4 q5)) (Tropic.Op.leSub q3 q4 q5) (Classical.byContradiction q26) :); have q28 := (Tropic.Lin.plus _ _ _ _ _ q23
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q12 q27) :); have q36 := (fun (q8 : ¬Tropic.Promo q3 false q10 q6) =>
                                                  have q29 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q11 0 q6 33 rfl rfl) q8 :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 0)) q29 (Tropic.Pack.spot
                                                  (Nat.pow 33 7)) q33 :); (Tropic.Lin.finish q3 q11 true q10 true (Tropic.Pack.spot (Nat.pow 33 5)) (@Tropic.spot_intro q3 _ 5 q10 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 33 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 33 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 5)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                  (Nat.pow 33 1)) 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                  (Nat.pow 33 5)) 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 33 6)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 7))))
                                                  (Tropic.Lin.plus _ _ _ _ _ q28 _ q34) 0 (@Tropic.checked q3 q11 _ 33 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q17) :) :); have q37 := (Tropic.Step.promo_cmp _ _ _ _
                                                  (Classical.byContradiction q36) :); have q47 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))) (@Tropic.Lin.ofGood q3 q11 _ q4 _ _ _ q12 q27) 2 :);
                                                  have q48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q46) _ q47 :); have q54 := (fun (q42 : ¬Tropic.Cmp q3 q41 q4 q6) =>
                                                  have q49 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q3 q11 0 q6 33 rfl rfl) q42 :); have q50 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 0)) q49 2 :);
                                                  have q52 := (Tropic.Lin.plus _ _ _ _ _ q48 _ (Tropic.Lin.plus _ _ _ _ _ q50 _ q51) :); (Tropic.Lin.finish q3 q11 true q4 true (Tropic.Pack.spot (Nat.pow 33 1))
                                                  (Tropic.spot_intro q3 q11 1 q4 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 5)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 1)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 5)) 1)))) 2) (Tropic.Pack.times (Tropic.Pack.swap
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))) 2)))) (Tropic.Pack.times
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 0)) 2) (Tropic.Pack.times (Tropic.Pack.spot
                                                  (Nat.pow 33 7)) 2))) q52 0 (@Tropic.checked q3 q11 _ 33 rfl rfl) (Tropic.Step.pos_one q3) :) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q11 1 q4 33 rfl rfl) _ _
                                                  (Tropic.spot_intro q3 q11 0 q6 33 rfl rfl) (Classical.byContradiction q54) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                  (Tropic.spot_intro q3 q11 0 q6 33 rfl rfl) _ _ (Tropic.spot_intro q3 q11 1 q4 33 rfl rfl) q7 (Tropic.Step.cmp_link _ q41 _ _ q37 q40) _ q55 q56 :); (Tropic.Mag.finish _ _ q57 :)
                                                exact Classical.byContradiction q58))
    · exact v.tight_south
  refine ⟨fun i => v.mass (x i), ?_, fun _ => ⟨mass_nn .., mass_le ..⟩, fun i h => ?_⟩
  · change Legal (fun i => (v.send _ (t i)).dim / O.dim)
    exact fun I =>
            plot_fun (α := fun i => NSA.Obj.El f.I) (β := fun i x => Scale.R G) fun J_1 r x_1 a =>
              Plot.app (α := fun i => Scale.R G) (β := fun i x => Scale.R G)
                (Scale.legal_div_const (dim O) J_1) (x := fun i => Sub.dim (send v (x (x_1 i)) (t (x_1 i))))
                (Plot.app (α := fun i => Obj.Sub O) (β := fun i x => Scale.R G)
                  (Plot.app (α := fun i => HX.Obj C) (β := fun i x => Obj.Sub x → Scale.R G)
                    (Sub.legal_dim J_1) (legal_auto O J_1))
                  (x := fun i => send v (x (x_1 i)) (t (x_1 i)))
                  (Plot.app (α := fun i => Band.Tight v.toBand (x (x_1 i))) (β := fun i x => Obj.Sub O)
                    (Plot.app (α := fun i => Sector V) (β := fun i x => Band.Tight v.toBand x → Obj.Sub O)
                      (legal_send v J_1) (x := fun i => x (x_1 i))
                      (plot_ite (α := fun i => Sector V) (c := fun i => ieval c (x_1 i) < 1 / 2)
                        (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ)
                          (fun ρ => LT.lt (α := ℝ) ρ.1.2 ρ.2)
                          (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                            (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
                              (legal_auto Transfer.Prog.empty J_1)
                              (Plot.app (α := fun i => NSA.Obj.El f.I) (β := fun i x => NSA.Obj.El (fixed ℝ))
                                (legal_ieval_const c J_1) (x := fun i => x_1 i)
                                ‹Plot (α := fun i => NSA.Obj.El f.I) (S := internalSpace Dyn) x_1›))
                            (legal_auto (1 / 2) J_1)))
                        (Plot.app (α := fun i => NSA.Obj.El f.I) (β := fun i x => Sector V) (f.leg J_1) (x :=
                          fun i => x_1 i) ‹Plot (α := fun i => NSA.Obj.El f.I) (S := internalSpace Dyn) x_1›)
                        (legal_auto v.south J_1)))
                    (x := fun i => t (x_1 i))
                    (plot_proof (p := fun i => Band.Tight v.toBand (x (x_1 i))) fun i => t (x_1 i))))
  · dsimp only
    rw [show x i = f.y i from if_pos (by (set_option backward.isDefEq.respectTransparency false in
                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          let q3 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                          let q6 := Tropic.Step.one q5
                                          have q7 := Tropic.Op.scaleMul _ _ _ q3 _ _ (Tropic.Op.divRow q5 q6 2) (Tropic.Op.oneRow q5)
                                          let q8 := Scale.R.val (g.charge (f.y i))
                                          let q9 := ieval c i - q8
                                          have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                          let q11 := Tropic.Op.inv q5 4
                                          let q12 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (@Scale.R.val G 4)
                                          let q13 : (Tropic.Basis q5) := { base := 55, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Op.inv q5 2) fun h => q6) (Tropic.fork q5 2 (fun h => q3) (Tropic.fork q5 3
                                                                             (fun h => Tropic.Op.sub q5 q3 (ieval c i)) fun h => ieval c i))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q9) fun h => q8) (Tropic.fork q5 7 (fun h => q11)
                                            (Tropic.fork q5 8 (fun h => q12) fun h => Tropic.Op.sub q5 q8 q12))) }
                                          have q14 := Tropic.spot_intro q5 q13 0 (Tropic.Op.inv q5 2) 55 rfl rfl
                                          have q15 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q13 2 q3 55 rfl rfl) _ _ q14 _ _ q7
                                          have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 55 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 55 rfl rfl) 2 1 (@Tropic.Op.scaleInv _ _ 0 1
                                            (@Tropic.Op.castRow _ 2))) _ (Tropic.Lin.rzTimes _ _ _ q15 2)
                                          have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 3 _ 55 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 4 _ 55 rfl rfl) q3 _
                                            (Tropic.spot_intro q5 q13 2 q3 55 rfl rfl) (@Tropic.Op.subRow q5 q3 _)) 2) _ (@Tropic.Lin.rzTimes q5 q13 _ (@Tropic.Lin.radd q5 q13 q9 _ (@Tropic.spot_intro q5 q13 5 q9 55 rfl rfl) q8 _
                                            (@Tropic.spot_intro q5 q13 6 q8 55 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 4 _ 55 rfl rfl) (@Tropic.Op.subRow q5 _ q8)) 2)
                                          have q18 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
                                          have q25 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
                                          have q26 := Tropic.Lin.rscale _ _ _ _ q14 _ _ (Tropic.spot_intro q5 q13 1 q6 55 rfl rfl) _ _ q25
                                          have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q15 2) _ (@Tropic.Lin.rzTimes q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 3 _ 55 rfl rfl) _ _
                                            (@Tropic.spot_intro q5 q13 4 _ 55 rfl rfl) q3 _ (Tropic.spot_intro q5 q13 2 q3 55 rfl rfl) (@Tropic.Op.subRow q5 q3 _)) 2)
                                          have q28 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 4)
                                          have q29 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q13 7 q11 55 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q6 55 rfl rfl) _ _ q28
                                          have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q13 _ (@Tropic.Lin.radd q5 q13 q9 _ (@Tropic.spot_intro q5 q13 5 q9 55 rfl rfl) q8 _ (Tropic.spot_intro q5 q13 6 q8 55 rfl rfl) _ _
                                            (@Tropic.spot_intro q5 q13 4 _ 55 rfl rfl) (@Tropic.Op.subRow q5 _ q8)) 2) _ (Tropic.Lin.rzNeg _ _ _ q29)
                                          have q31 := Tropic.Op.scaleMul _ _ _ q12 _ _ (Tropic.Op.divRow q5 q6 4) (Tropic.Op.oneRow q5)
                                          have q32 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q13 8 q12 55 rfl rfl) _ _ (Tropic.spot_intro q5 q13 7 q11 55 rfl rfl) _ _ q31
                                          have q33 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q32) 4
                                          have q34 := Tropic.Lin.rzPlus _ _ _ q33 _ (@Tropic.Lin.rzTimes q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 9 _ 55 rfl rfl) q12 _ (Tropic.spot_intro q5 q13 8 q12 55 rfl rfl) q8 _
                                            (Tropic.spot_intro q5 q13 6 q8 55 rfl rfl) (@Tropic.Op.subRow q5 q8 q12)) 4)
                                          have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27) _ (Tropic.Lin.rzPlus _ _ _ q30 _ q34)
                                          let q39 := Tropic.Step.two q5
                                          have q40 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q9) (@Iff.refl _) (r i)
                                          have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q13 _ (Tropic.Lin.rzNeg _ _ _ q32) 2) _ (@Tropic.Lin.rzTimes q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _
                                            (@Tropic.spot_intro q5 q13 9 _ 55 rfl rfl) q12 _ (Tropic.spot_intro q5 q13 8 q12 55 rfl rfl) q8 _ (Tropic.spot_intro q5 q13 6 q8 55 rfl rfl) (@Tropic.Op.subRow q5 q8 q12)) 2)
                                          have q43 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27) _ (Tropic.Lin.rzPlus _ _ _ q30 _ q42)
                                          have q48 := Tropic.spot_intro q5 q13 9 (Tropic.Op.sub q5 q8 q12) 55 rfl rfl
                                          have q49 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ q8 (@Scale.R.val G (1 / 4))) (Tropic.Good q5 true true (Tropic.Op.sub q5 q8 q12)) (Tropic.Op.leSub q5 q8 q12) (@Iff.mp _ _ (@RTrop.le G _ _) h)
                                          have q50 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 9))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q48 q49) 2
                                          have q57 := fun (q55 : Tropic.Good q5 false false q11) => Tropic.Op.scalePos _ _ _ _ q28 (Tropic.Step.of_zero _ _ true q55)
                                          have q64 := fun (q62 : Tropic.Good q5 false false q12) => Tropic.Op.scalePos q5 q12 3 0 (Tropic.Op.chain _ q12 _ 1 1 _ _ q31 q28) (Tropic.Step.of_zero q5 q12 true q62)
                                          have q65 := Tropic.Step.cmp_link q5 (Scale.v G) q12 q6 (@Scale.R.mod G (1 / 4)) q64
                                          have q81 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 9))) (@Tropic.Lin.ofGood q5 q13 _ q8 _ _ _ q48 q49) 4
                                          have q89 := fun (q1 : ¬ieval c i < q3) => have q20 := (fun (q19 : ¬Tropic.Op.le q5 q3 (ieval c i)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q5 _ q3) q19) :); have q21 := (@Iff.mp _
                                            (Tropic.Good q5 true true (Tropic.Op.sub q5 q3 (ieval c i))) (Tropic.Op.leSub q5 q3 (ieval c i)) (Classical.byContradiction q20) :); have q22 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _
                                            (@Tropic.spot_intro q5 q13 3 _ 55 rfl rfl) q21 :); have q23 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))) q22 2 :); have q36 := (Tropic.Lin.times _ _ _ _
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))) (@Tropic.Lin.ofGood q5 q13 _ q8 _ _ _ (@Tropic.spot_intro q5 q13 3 _ 55 rfl rfl) q21) 2 :); have q37 := (Tropic.Lin.plus _ _ _ _ _
                                            (Tropic.Lin.ofZero _ _ true q8 _ q35) _ q36 :); have q44 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))) (@Tropic.Lin.ofGood q5 q13 _ q11 _ _ _
                                            (@Tropic.spot_intro q5 q13 3 _ 55 rfl rfl) q21) 2 :); have q45 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q43) _ q44 :); have q53 := (fun
                                            (q41 : ¬Tropic.Promo q5 true q11 q9) => have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q13 5 q9 55 rfl rfl) q41 :); have q47 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 55 5))) q46 2 :); have q51 := (Tropic.Lin.plus _ _ _ _ _ q45 _ (Tropic.Lin.plus _ _ _ _ _ q47 _ q50) :); (Tropic.Lin.finish q5 q13 true q11 true (Tropic.Pack.spot
                                            (Nat.pow 55 7)) (Tropic.spot_intro q5 q13 7 q11 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                            (Nat.pow 55 0)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                            (Nat.pow 55 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 0)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3))
                                            (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 55 5)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                            (Tropic.Pack.spot (Nat.pow 55 7)) 4) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 1)) 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 7)) 1)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 6)))) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 55 3))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 9))) 2))) q51 1
                                            (@Tropic.checked q5 q13 _ 55 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q28) :) :); have q54 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q53) :); have q68 := (fun
                                            (q61 : Tropic.Cmp q5 q39 q6 q9) => have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q6 55 rfl rfl) _ _ (Tropic.spot_intro q5 q13 5 q9 55 rfl rfl) q61 q65 (Tropic.Mag.twoMark q5
                                            (Scale.v G)) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 5 q9 55 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q6 55 rfl rfl) q40
                                            (Tropic.Step.cmp_link _ q39 _ _ q54 q57) _ q66 (@Tropic.checked q5 q13 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q67 :) :); have q69 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                            (Tropic.spot_intro q5 q13 5 q9 55 rfl rfl) q68 :); have q70 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5))) q69 2 :); have q73 := (fun
                                            (q58 : ¬Tropic.Cmp q5 q39 q6 q8) => have q59 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q13 6 q8 55 rfl rfl) q58 :); have q60 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 55 6))) q59 2 :); have q71 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q18 _ q23) _ (Tropic.Lin.plus _ _ _ _ _ q60 _ q70) :);
                                            (Tropic.Lin.finish q5 q13 true q6 true (Tropic.Pack.spot (Nat.pow 55 1)) (Tropic.spot_intro q5 q13 1 q6 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 0)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 1)) 1))) (Tropic.Pack.times (Tropic.Pack.plus
                                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 0)) 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) 2) (Tropic.Pack.times (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 5)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4)))) 2))) (Tropic.Pack.times (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 55 3))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 6))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 55 5))) 2))) q71 0 (@Tropic.checked q5 q13 _ 55 rfl rfl) (Tropic.Step.pos_one q5) :) :); have q74 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q73) q65 :);
                                            have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q6 55 rfl rfl) _ _ (Tropic.spot_intro q5 q13 6 q8 55 rfl rfl) (Classical.byContradiction q73) q65 (Tropic.Mag.twoMark q5
                                            (Scale.v G)) :); have q78 := (fun (q38 : Tropic.Cmp q5 q39 q8 q9) => have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 6 q8 55 rfl rfl) _ _
                                            (Tropic.spot_intro q5 q13 5 q9 55 rfl rfl) q38 q74 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 5 q9 55 rfl rfl) _ _
                                            (Tropic.spot_intro q5 q13 1 q6 55 rfl rfl) q40 (Tropic.Step.cmp_link _ q39 _ _ q54 q57) _ (Tropic.Mag.plus _ _ _ _ q75 _ q76) (@Tropic.checked q5 q13 _ 55 rfl rfl) :);
                                            (Tropic.Mag.finish _ _ q77 :) :); have q79 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q13 5 q9 55 rfl rfl) q78 :); have q80 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 55 5))) q79 2 :); have q82 := (Tropic.Lin.plus _ _ _ _ _ q37 _ (Tropic.Lin.plus _ _ _ _ _ q80 _ q81) :); have q84 := (fun (q24 : ¬Tropic.Good q5 true true q8) =>
                                            Tropic.Lin.finish q5 q13 true q8 true (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.spot_intro q5 q13 6 q8 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 0)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.times
                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 0)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 5)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4)))) 2)
                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 7)) 4) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 1)) 1))))) (Tropic.Pack.plus
                                            (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 7)) 1)))) 4)
                                            (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 6)))) 4))))
                                            (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5))) 2) (Tropic.Pack.times
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 9))) 4))) q82 1 (@Tropic.checked q5 q13 _ 55 rfl rfl) q24 :); have q85 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _
                                            (Tropic.spot_intro q5 q13 6 q8 55 rfl rfl) (Classical.byContradiction q84) :); have q86 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 6))) q85 2 :);
                                            have q87 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q18 _ q23) _ (Tropic.Lin.plus _ _ _ _ _ q86 _ q70) :);
                                            (Tropic.Lin.finish q5 q13 true q6 true (Tropic.Pack.spot (Nat.pow 55 1)) (@Tropic.spot_intro _ _ 1 _ 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 0)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 1)) 1))) (Tropic.Pack.times (Tropic.Pack.plus
                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 0)) 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) 2) (Tropic.Pack.times (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 5)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4)))) 2))) (Tropic.Pack.times (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 55 3))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 6))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 55 5))) 2))) q87 0 (@Tropic.checked q5 q13 _ 55 rfl rfl) (Tropic.Step.pos_one q5) :)
                                          exact Classical.byContradiction q89))]

end Guard

namespace Forest
variable {v} {J : NSA.Obj.{0}} {tile : J → V.Sector} (f : v.Forest tile)

def bill (i : f.I) := G.res (f.time i) * rent G

theorem speed (i) : 0 ≤ (f.time i : ℝˢ) ∧ G.Mod (f.time i) := by
  have p : 0 ≤ (f.time i : ℝˢ) := by norm_cast; exact zero_le
  have e : (f.time i : ℝˢ) ≤ iterCap := by exact_mod_cast f.ltCap i
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (f.time i)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q11 := fun (q9 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q9)
   have q12 := And.left (iter_props (@coarse G H κ C κ₂ E ledgerD V O v))
   have q14 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast iterCap) fun h => Tropic.Op.sub q5 q2 (hnatCast iterCap)) }) 2
     (hnatCast iterCap) 7 rfl rfl
   have q15 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast iterCap) fun h => Tropic.Op.sub q5 q2 (hnatCast iterCap)) }) 3 (Tropic.Op.sub q5 q2
     (hnatCast iterCap)) 7 rfl rfl
   have q16 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hnatCast iterCap))) (Tropic.Op.leSub q5 q2 (hnatCast iterCap)) e
   have q25 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast iterCap) fun h => Tropic.Op.sub q5 q2 (hnatCast iterCap)) }) 0 q6 7 rfl rfl
   have q28 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast iterCap) fun h => Tropic.Op.sub q5 q2 (hnatCast iterCap)) }) 1 q2 7 rfl rfl
   have q29 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast iterCap) fun h => Tropic.Op.sub q5 q2 (hnatCast iterCap)) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q31 := fun (q1 : ¬(0 ≤ q2 ∧ Scale.Mod G q2)) => have q8 := (fun (q3 : Tropic.Cmp q5 (Scale.v G) q2 q6) => have q7 := (@And.intro _ (Scale.Mod G q2) (trop_hnatCast (f.time i)) q3 :); (q1 q7 :) :); have q21 := (fun
     (q19 : Tropic.Good q5 true true q2) => have q20 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (f.time i)) q19 :); (Tropic.Step.cmp_z _ _ _ _ q8 q20 :) :); have q23 := (fun (q13 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2
     (hnatCast iterCap)) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q13) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))
     (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q15 q16) :); have q18 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _
     (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q17 :); (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast iterCap)
     fun h => Tropic.Op.sub q5 q2 (hnatCast iterCap)) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
     (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q18 0
     (@Tropic.checked q5 _ _ 7 rfl rfl) q21 :) :); have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q8) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q25 q12 q24
     (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q27 := (Tropic.Mag.plus _ _ _ _ q26 _ (@Tropic.Mag.weak q5 _ _ _ q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ _ q14 (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q8)
     (@Tropic.Mag.twoMark q5 _)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q28 q8 q11 _ q27 q29 :); (Tropic.Mag.finish _ _ q30 :)
   exact Classical.byContradiction q31)

theorem bill_leg : Legal f.bill := by
  change Legal (fun i => G.res' _ (f.speed i).2 * rent G)
  exact fun I =>
          plot_fun fun J_1 r x a =>
            Plot.app
              (Plot.app (Scale.legal_mul J_1)
                (Plot.app
                  (Plot.app (Scale.legal_res' J_1)
                    (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2)
                      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1)
                        (Plot.app (f.ltLeg J_1) ‹Plot x›))))
                  (plot_proof fun i => (speed f (x i)).right)))
              (legal_auto (rent G) J_1)

theorem bill_nn (i) : 0 ≤ f.bill i :=
  mul_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                  let q2 := Scale.res G (hnatCast (f.time i))
                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                  let q5 := Tropic.Step.one q4
                  let q6 := Scale.R.val q2
                  let q7 := hnatCast (f.time i) - q6
                  have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 q7) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@And.right _ _ (@speed G H κ C κ₂ E V O v J tile f i)))
                  let q10 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6
                  let q11 : (Tropic.Basis q4) := { base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q5) fun h => q10)) (Tropic.fork q4 3 (fun h => q6) (Tropic.fork q4 4 (fun h => hnatCast
                    (f.time i)) fun h => Tropic.Step.zero q4)) }
                  have q12 := Tropic.spot_intro q4 q11 4 (hnatCast (f.time i)) 9 rfl rfl
                  have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 q6 9 rfl rfl) _ _ q12 (Tropic.Op.subRow q4 (hnatCast (f.time i)) q6)
                  have q14 := Tropic.Lin.ofGood _ _ true q6 false _ _ q12 (trop_hnatCast (f.time i))
                  let q26 := Tropic.Step.two q4
                  have q38 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 q10 _ (Tropic.spot_intro q4 q11 2 q10 9 rfl rfl) q6 _ (Tropic.spot_intro q4 q11 3 q6 9 rfl rfl) _ _
                    (@Tropic.spot_intro q4 q11 5 _ 9 rfl rfl) (@Tropic.Op.subRow q4 _ q6)))
                  have q39 := Tropic.spot_intro q4 q11 5 (Tropic.Step.zero q4) 9 rfl rfl
                  have q47 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                  have q49 := fun (q1 : ¬0 ≤ q2) => have q19 := (fun (q18 : Tropic.Good q4 true false q6) => q1 (@Iff.mpr _ _ (@RTrop.le G _ q2) q18) :); have q21 := (fun (q9 : ¬Tropic.Promo q4 true q6 q7) =>
                    have q15 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q7 9 rfl rfl) q9 :); have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 4)) q14 (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 9 0))) q15 :); have q17 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q13) _ q16 :); (Tropic.Lin.finish q4 q11 true q6 false (Tropic.Pack.spot (Nat.pow 9 3))
                    (@Tropic.spot_intro q4 _ 3 q6 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))
                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q17 0 (@Tropic.checked q4 q11 _ 9 rfl rfl) q19 :) :); have q22 := (Tropic.Step.promo_cmp _ _ _ _
                    (Classical.byContradiction q21) :); have q25 := (fun (q23 : Tropic.Good q4 false false q6) => have q24 := (@Iff.mpr _ (Tropic.Good q4 true false q6) (@RTrop.le G 0 q2) (Tropic.Step.of_zero q4 q6 false q23) :);
                    (q1 q24 :) :); have q31 := (fun (q28 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q6) => have q29 := (Tropic.Step.of_zero q4 q6 false (@Iff.mp _ _ (@Tropic.Op.eqZero q4 q6) q28) :); have q30 := (@Iff.mpr _
                    (Tropic.Good q4 true false q6) (@RTrop.le G 0 q2) q29 :); (q1 q30 :) :); have q32 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q2) (Iff.mpr (@Iff.refl _) q31) :); have q34 := (fun (q27 : ¬Tropic.Cmp q4
                    (Scale.v G) q5 q10) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q10) (@Iff.refl _) q32 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q5 9 rfl rfl) _ _
                    (Tropic.spot_intro q4 q11 2 q10 9 rfl rfl) (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q36 := (Tropic.Mag.weak _ _ _ q26 _ _
                    (Tropic.spot_intro q4 q11 3 q6 9 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q7 9 rfl rfl) q22 q25 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34)
                    (Tropic.Step.cmp_z _ _ _ _ q8) :); have q44 := (fun (q37 : ¬Tropic.Cmp q4 q26 q10 q6) => have q40 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q11 3 q6 9 rfl rfl) q37 :);
                    have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ false q10 true _ _ q39 rfl) (Tropic.Pack.spot (Nat.pow 9 3)) q40 :);
                    (Tropic.Lin.finish q4 q11 false q10 true (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q4 q11 2 q10 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.spot (Nat.pow 9 3))))
                    (Tropic.Lin.plus _ _ _ _ _ q38 _ q41) 0 (@Tropic.checked q4 q11 _ 9 rfl rfl) q42 :) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 2 q10 9 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 q6 9 rfl rfl)
                    (Classical.byContradiction q44) q42 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q46 := (Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.plus _ _ _ _ q36 _ q45) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _
                    (Tropic.spot_intro q4 q11 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q5 9 rfl rfl) q8 (Tropic.Step.cmp_link _ q26 _ _ q22 q25) _ q46 q47 :); (Tropic.Mag.finish _ _ q48 :)
                  exact Classical.byContradiction q49)) (rent_nn v.coarse)

theorem bill_pay {i j} (e : f.time j = f.time i + 1) :
    f.bill j = f.bill i + rent G := by
  rw [bill,bill,e]
  push_cast
  simp [Scale.res_add (f.speed i).2 G.mod_one,add_mul]

theorem early {i} (h : f.bill i < fineRate G) : f.time i < iterCap := by
  apply (f.ltCap i).lt_of_ne
  intro e
  rw [bill,e,rent,mul_div_cancel₀ _ (iter_props v.coarse).2.ne'] at h
  exact lt_irrefl _ h

end Forest
end OAI.NumberTheory.RankCircuits.XTR.Vertical
