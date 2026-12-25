-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Rebase.Wind
public import OAI.NumberTheory.EllipticRank.Rebase.SplitKit
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open OAI.NumberTheory.RankCircuits.HX.Obj

section
variable {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : C.Obj}

theorem leak_pad {V W U : Y.Sub} (h : V ≤ W ⊔ U) :
    V.leak U ≤ W.leak U := by
  have := Sub.leak_mono_left h U
  rwa [Sub.sup_leak,sup_idem,Sub.leak_self,add_zero] at this

/-- Strip digits over a short sequence of shifts. -/
theorem winddown {U : X.Sub} {V : Y.Sub} {n : ℕˢ} (hn : G.Mod n)
    {g : Y ⟶ₕ Y} (gv : g.image V ≤ V)
    (p : ℕˢ → (Y ⟶ₕ Y)) (start : p 0 = Hom.id _)
    (step : ∀ i, p (i+1) = (p i).comp g) (stop : p n = 0)
    (f : ℕˢ → (X ⟶ₕ Y))
    (digit : ∀ i, ∃ t : X ⟶ₕ Y, t.image U ≤ V ∧ f i = t + g.comp (f (i+1)))
    (lp : Legal p) (lf : Legal f) :
    (f 0).image U ≤ V := by
  have preserve (i : ℕˢ) (mi : G.Mod i) : (p i).image V ≤ V := by
    have down := Legal.descend (f := fun j => ((p j).image V).leak V) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sub.legal_leak J) (legal_auto Y J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J)
                                                                            (legal_auto Y J)) (legal_auto Y J)) (Plot.app (lp J) ‹Plot x›)) (legal_auto V J))) (legal_auto V J)) mi
      (fun j _ => by
        rw [step,Hom.image_comp]
        exact Sub.leak_mono_left (Hom.image_mono _ gv) _)
    rw [start,image_identity,Sub.leak_self] at down
    exact Sub.leak_eq_zero.mp (le_antisymm down (Sub.leak_nonneg _ _))
  have climb : (((p 0).comp (f 0)).image U).leak V ≤ (((p n).comp (f n)).image U).leak V := by
    apply Legal.ascend (f := fun i => (((p i).comp (f i)).image U).leak V) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sub.legal_leak J) (legal_auto Y J)) (Plot.app (Plot.app (Plot.app (Plot.app
                                                                                 (Hom.legal_image J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto X J))
                                                                                 (legal_auto Y J)) (legal_auto Y J)) (Plot.app (lp J) ‹Plot x›)) (Plot.app (lf J) ‹Plot x›))) (legal_auto U J))) (legal_auto V J)) hn
    intro i hi
    apply leak_pad
    rw [Hom.image_le]
    intro _ x hx
    obtain ⟨t,h,e⟩ := digit i
    have pv := preserve i (by
      have : (0 : ℝˢ) ≤ i ∧ (i:ℝˢ) ≤ n := by
        (suffices q0 : ∀ (x29 : ℕ), ∀ {x30 : ℕ}, (x29 < x30) → @And (@LE.le ℝ _ 0 (Nat.cast x29)) (@LE.le ℝ _ (Nat.cast x29) (Nat.cast x30)) from (by
            set_option backward.isDefEq.respectTransparency false in
            have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2 (@Transfer.Prog.models_empty q1) q3 :);
              have q24 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
              have q23 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q9.stage)
              (@Transfer.tr_std q9.stage ℝ 0) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
              have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast i) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast i) _ (fun i => Nat.cast (q2 (q9.run i))) q11 q13 :);
              have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast i) _ (fun i => Nat.cast (q2 (q9.run i)))
              (@Transfer.Prog.models_empty q9.stage) q13 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :);
              have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q4 (q9.run i))) q16 q18 :);
              have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q19 :); have q22 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q15 q20) (fun (q21 : ShelfModel.Sample) => q0 _ (q10 q21)) :);
              (Transfer.doneBase q9.stage _ q22 :) :); (Transfer.dischargeProof _ _ _ hi _ q8 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :)
            exact Transfer.doneClose _ _ q28); clear n hn stop i hi e; intro i n hi); exact ⟨by positivity,by exact_mod_cast hi.le⟩
      (set_option backward.isDefEq.respectTransparency false in
       let q2 : (Hy ℝ) := hnatCast i
       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
       let q6 := Tropic.Step.one q5
       have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
       let q10 := Tropic.Op.sub q5 q2 (hnatCast n)
       let q11 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => q10) }
       have q12 := Tropic.spot_intro q5 q11 2 (hnatCast n) 7 rfl rfl
       have q13 := @Iff.mp _ (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 q2 (hnatCast n)) (And.right this)
       have q14 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q11 3 q10 7 rfl rfl) q13
       have q25 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
       have q27 := fun (q1 : ¬Scale.Mod G q2) => have q19 := (fun (q17 : Tropic.Good q5 true true q2) => have q18 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast i) q17 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1 q18 :) :);
         have q21 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (hnatCast n)) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q9)
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q14 :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _
         (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q15 :); (Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot (Nat.pow 7 1))
         (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q16 0 (@Tropic.checked q5 q11 _ 7 rfl rfl) q19 :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _
         (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) hn q22 (Tropic.Mag.rootMark q5 (Scale.v G)) :);
         have q24 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) _ _ q12 (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :);
         have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q23 _ q24) q25 :); (Tropic.Mag.finish _ _ q26 :)
       exact Classical.byContradiction q27))
    have v := pv ((p i).mem_image_of_mem (h (t.mem_image_of_mem hx)))
    rw [Hom.mem_preimage,e]
    exact Sub.mem_sup.mpr ⟨_,Hom.mem_image_of_mem _ hx,_,v,by rw [step]; simp [add_comm]⟩
  have nil : ((p n).comp (f n)).image U ≤ V := by
    rw [stop,Hom.image_le]; intro _ _ _; simp
  rw [Sub.leak_eq_zero.mpr nil,start,Hom.id_comp] at climb
  exact Sub.leak_eq_zero.mp (le_antisymm climb (Sub.leak_nonneg _ _))

end

namespace Plates
variable (z : Plates true) [Rooted z]

/-- Global branch action on double-bar slot (use for canonical flight). -/
def branch₂ (s p A) := z.air.fly₂ s p (z.atPrime p A)
theorem legal_branch₂ : Legal z.branch₂ := by unfold branch₂; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app ((air z).legal_fly₂ J_2) (Plot.app
                                                (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
                                                (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × (Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K))
  (fun ρ => FinEmb ρ.1.1.1.2.K ρ.1.1.2 → Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun ρ x => ρ.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ =>
  Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.toAmbient.1) J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))
  (legal_auto z.L J_2)) ‹Plot x_2›))

end Plates

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
variable {s p} (hs : z.Live s) (hp : z.Has p)
include u hs hp

set_option maxHeartbeats 4000000 in
theorem branch₂ {A} (a : z.OkB A) (ha : z.FliesB s p .canon .canon A) :
    (z.branch₂ s p A).image (z.knot₂ U s p) ≤ z.knot₂ U s p := by
  obtain ⟨k,hk,stop⟩ := z.exists_stop hs hp
  obtain ⟨f,e,j⟩ := z.peel_chain p (z.sepBill s p) a
  have flies_next (i) : z.FliesB s p .canon .canon (f (i+1)) := by
    obtain ⟨F,hF,m⟩ := (j i).1
    rw [m, Params.liftPow, Plates.FliesB,z.atPrime_mul]
    exact z.flies_cleared (hF.okLocal p) s
  rw [← e]
  have keep : (z.wind₂ s p z.n).image (z.knot₂ U s p) ≤ z.knot₂ U s p :=
    u.ver₂_short hs hp (z.ok_powMat p z.n) (by
      have fe : z.fare p z.n = p.log := by
        have n := z.n_pos
        (suffices q0 : ∀ (capture : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture) → ∀ {p : Nat.Primes}, Int.cast (Nat.cast capture) * Real.log (Nat.cast p.val) / Nat.cast capture = Real.log (Nat.cast p.val) from (by
            set_option backward.isDefEq.respectTransparency false in
            let q4 := z.n
            let q12 : (Hy ℤ) := hnatCast q4
            let q13 : (Hy ℝ) := hintCast q12
            let q14 := q13 * HPrime.log p
            let q15 : (Hy ℝ) := hnatCast q4
            have q16 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q14 q15
            have q17 := @instMulHy._proof_1 ℝ Real.instMul q13 (HPrime.log p)
            have q23 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
            have q42 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q40 := (fun
              (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q6 :); have q39 := (fun
              (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), 0 < q2 (q8.run i)) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage)
              (@Rep.reidx q1 _ _ _ q2 q3 q8) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q4) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q12 _ (fun i => Nat.cast (q2
              (q8.run i))) (@Transfer.Prog.models_empty q8.stage) q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast q12) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
              (fixed ℝ) _ q13 _ (fun i => Int.cast (Nat.cast (q2 (q8.run i)))) (@Transfer.Prog.models_empty q8.stage) q21 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q18 :);
              have q37 := (fun (q10 : ShelfModel.Sample → Nat.Primes) (q11 : Rep q8.stage p q10) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q10 (@Transfer.Prog.models_empty q8.stage) q11 :);
              have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q10 i).val)
              (@Transfer.Prog.models_empty q8.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HPrime.num p) _ (fun i => Nat.cast (q10 i).val) (@Transfer.Prog.models_empty q8.stage)
              (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q26) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num p)) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HPrime.log p) _
              (fun i => Real.log (Nat.cast (q10 i).val)) q22 q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q14 _ (fun i => Int.cast (Nat.cast (q2 (q8.run i))) * Real.log (Nat.cast (q10 i).val))
              (@Transfer.Prog.models_empty q8.stage) (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q29) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q15 _ (fun i => Nat.cast (q2 (q8.run i))) q30 q31 :);
              have q33 := (Transfer.tr_eq _ _ (Params.fare z.toParams p q12) (HPrime.log p) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q32) q28 :); have q35 := (fun (q34 : ShelfModel.Sample) => @q0 _ (q9 q34) (q10 q34) :);
              (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q33 q35) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type Nat.Primes) q37 :) :); (Transfer.dischargeProof _ _ _ n _ q7 q39 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q40 :)
            exact Transfer.doneClose _ _ q42); clear p hp branch₂ ha stop j flies_next n; intro capture n p); push_cast; field_simp
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := z.toParams
       let q3 := q2.toSettings
       let q4 := q3.n
       let q5 : (Hy ℤ) := hnatCast q4
       let q6 := Params.ht q2 (Params.powMat q2 p q5)
       have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
       let q9 := Scale.v q3.G
       let q10 := Tropic.Step.one q8
       have q11 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.h) q9 q10) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
       have q12 := Tropic.Step.cmp_link q8 (Scale.v q3.sharp) q9 q10 (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q11)
       let q14 := Scale.v (Params.d q2)
       let q15 := hintCast q5 * HPrime.log p / hnatCast q4
       let q16 := Tropic.Op.sub q8 q15 (HPrime.log p)
       let q17 := Tropic.Op.sub q8 q6 q15
       let q18 : (Tropic.Basis q8) := { base := 11, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q6) (Tropic.fork q8 2 (fun h => HPrime.log p) fun h => q14)) (Tropic.fork q8 5 (Tropic.fork q8 4
         (fun h => Tropic.Step.cost q8 q14) fun h => q16) (Tropic.fork q8 6 (fun h => q15) fun h => q17)) }
       have q19 := Tropic.spot_intro q8 q18 2 (HPrime.log p) 11 rfl rfl
       have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q18 5 q16 11 rfl rfl) _ _ q19 _ _ (Tropic.spot_intro q8 q18 6 q15 11 rfl rfl) (Tropic.Op.subRow q8 q15 (HPrime.log p))
       have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q18 7 q17 11 rfl rfl) _ _ (Tropic.spot_intro q8 q18 6 q15 11 rfl rfl) _ _ (Tropic.spot_intro q8 q18 1 q6 11 rfl rfl) (Tropic.Op.subRow q8 q6 q15)
       have q22 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21)
       let q24 := Params.fare q2 p q5
       have q25 := @Iff.mp (q24 = HPrime.log p) (Tropic.Good q8 false false q16) (Tropic.Op.eqSub q8 q15 (HPrime.log p)) fe
       have q26 := Tropic.Lin.ofGood q8 q18 true q6 true q16 (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q8 q18 5 q16 11 rfl rfl) (Tropic.Step.of_zero _ _ true q25)
       have q27 := @Iff.mp (q6 ≤ q24) (Tropic.Good q8 true true q17) (Tropic.Op.leSub q8 q6 q15) (Params.ht_powMat q2 p q4)
       have q28 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q8 q18 7 q17 11 rfl rfl) q27
       have q29 := Tropic.Lin.plus q8 q18 true q6 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) q28
       let q36 := Tropic.Step.two q8
       let q38 := Tropic.Mag.join q8 q14 (Scale.v q3.u)
       have q39 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q38)
       have q42 := Tropic.checked q8 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
       have q44 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q18 0 q10 11 rfl rfl)
       have q45 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q18 4 _ 11 rfl rfl) (@Tropic.Mag.leftMark q8 q38 q14 _ (Tropic.Mag.rootMark q8 q38))
       have q46 := @Iff.mp _ (¬Tropic.Cmp q8 (Params.floorWide q2) q14 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
       have q47 := Tropic.spot_intro q8 q18 4 (Tropic.Step.cost q8 q14) 11 rfl rfl
       have q48 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q8 q18 3 q14 11 rfl rfl) _ _ q47 (Tropic.Step.cost_lb q8 q14) (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.twoMark q8 q38)
       have q49 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q44) _ (Tropic.Mag.plus _ _ _ _ q45 _ q48)
       have q50 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q18 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q8 q18 3 q14 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))) q12 _ q49
         (@Tropic.checked q8 q18 _ 11 rfl rfl)
       have q52 := fun (q1 : ¬Scale.Mod (Params.d q2) q6) => have q32 := (fun (q30 : Tropic.Good q8 true true q6) => have q31 := (Tropic.Step.sign_zero q8 q6 (@Params.ht_nonneg q2 _) q30 :); (Tropic.Step.cmp_z q8 q14 q6 q10 q1 q31 :) :);
         have q34 := (fun (q13 : ¬Tropic.Promo q8 true q6 (HPrime.log p)) => have q23 := (Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q19 q13) :);
         (Tropic.Lin.finish q8 q18 true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q8 _ 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))))
         (Tropic.Lin.plus _ _ _ _ _ q23 _ q29) 0 (@Tropic.checked q8 q18 _ 11 rfl rfl) q32 :) :); have q35 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q34) :); have q37 := (Tropic.Step.cmp_link _ q36 _ _ q35
         (Tropic.Step.cmp_z q8 q14 q6 q10 q1) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ (Tropic.spot_intro q8 q18 0 q10 11 rfl rfl) (Tropic.Op.impApp _ _ (Settings.on_p q3 p) hp) q37 q39 :);
         have q41 := (Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q8 q18 1 q6 11 rfl rfl) _ _ q19 q35 (Tropic.Step.cmp_z q8 q14 q6 q10 q1) (Tropic.Mag.twoMark q8 q38) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q8 q18 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q8 q18 1 q6 11 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q40 _ q41) q42 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q43 q50) :)
       exact Classical.byContradiction q52))
  refine winddown (lp := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plates.legal_wind₂ z J) (legal_auto s J)) (legal_auto p J)) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ =>
    ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) ‹Plot x›) (legal_auto z.n J))))
    (lf := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plates.legal_branch₂ z J) (legal_auto s J)) (legal_auto p J)) (Plot.app (legal_ieval_const f J) ‹Plot x›)) hk keep (fun i => z.wind₂ s p (i*z.n)) ?_ ?_ stop
    (fun i => z.branch₂ s p (f i)) ?_
  · rw [show 0*z.n = 0 by (suffices q0 : ∀ (capture : ℕ), @Eq ℕ (@HMul.hMul ℕ ℕ ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture) (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) from (by
                              set_option backward.isDefEq.respectTransparency false in
                              have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 z.n q2) => have q4 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 0 z.n) _
                                (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :);
                                have q5 := (Transfer.tr_eq _ _ _ _ _ _ q4 (@Transfer.tr_std q1 ℕ 0) :); have q7 := (Transfer.finish _ _ q5 (fun (q6 : ShelfModel.Sample) => q0 (q2 q6)) :); (Transfer.doneBase q1 _ q7 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q8 :)
                              exact Transfer.doneClose _ _ q10); intro capture); simp, z.wind₂_zero hs hp]
  · intro i
    rw [show (i+1)*z.n = i*z.n+z.n by (suffices q0 : ∀ (x21 : ℕ), ∀ (capture : ℕ), @Eq ℕ (@HMul.hMul ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x21 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) capture) (x21 * capture + capture) from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          let q6 := z.n
                                          let q13 := i * q6
                                          have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q7 (@Transfer.tr_std q1 ℕ 1) :);
                                            have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat i 1) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (i + 1) _ (fun i => q2 i + 1)
                                            (@Transfer.Prog.models_empty q1) q9 :); have q22 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 q6 q4) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ q4 q10 q5 :);
                                            have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (i + 1) q6) _ q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ q4 q7 q5 :);
                                            have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat i q6) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => q2 i * q4 i)
                                            (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ q4 q16 q5 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
                                            (@instAddHy._proof_1 ℕ instAddNat q13 q6) _ q17 :); have q20 := (fun (q19 : ShelfModel.Sample) => q0 (q2 q19) (q4 q19) :); have q21 := (Transfer.finish _ _
                                            (Transfer.tr_eq _ _ _ _ _ _ q12 q18) q20 :); (Transfer.doneBase q1 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :)
                                          exact Transfer.doneClose _ _ q26); clear i; intro i capture); ring,z.wind₂_add hs hp]
  intro i
  obtain ⟨C,o,r,q⟩ := (j i).2
  have fly : z.FliesB s p .canon .canon (f i) := by
    have cases' : i = 0 ∨ ∃ l, i = l+1 := by
      (suffices qqq0 : ∀ (x25 : ℕ), @Or (@Eq ℕ x25 (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0)) (@Exists ℕ (fun (l : ℕ) => @Eq ℕ x25 (@HAdd.hAdd ℕ ℕ ℕ _ l (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))) from (by
          set_option backward.isDefEq.respectTransparency false in
          have qq20 := fun (qq1 : ShelfModel.Stage) => have qq18 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 i qq2) => have qq4 := (Transfer.tr_eq _ _ _ _ _ _ qq3 (@Transfer.tr_std qq1 ℕ 0) :); have qq13 := (fun (qq5 : NSA.Obj.El
            (fixed ℕ)) (qq6 : Reidx qq1) (qq7 : ShelfModel.Sample → ℕ) (qq8 : Rep qq6.stage qq5 qq7) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq5 _ qq7 (@Transfer.Prog.models_empty qq6.stage) qq8 :);
            have qq10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) qq9 (@Transfer.tr_std qq6.stage ℕ 1) :); have qq11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat qq5 1) _ qq10 :);
            (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx qq3 qq6) qq11 :) :); have qq14 := (@Transfer.tr_ex qq1 (fixed ℕ) (fun i => ℕ) (fun l => i = l + 1) (fun i l => qq2 i = l + 1) (@Transfer.tr_std qq1 Type ℕ) qq13 :); have qq16 := (fun
            (qq15 : ShelfModel.Sample) => qqq0 (qq2 qq15) :); have qq17 := (Transfer.finish _ _ (Transfer.tr_or _ _ _ _ qq4 qq14) qq16 :); (Transfer.doneBase qq1 _ qq17 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq18 :)
          exact Transfer.doneClose _ _ qq20); clear i q; intro i)
      cases i <;> simp
    rcases cases' with eq|⟨l,eq⟩
    · rwa [eq,e]
    · rw [eq]; exact flies_next l
  have t := z.fliesB_mul
    (show z.FliesB s p .canon .canon (z.vert (z.powMat p z.n)) from z.flies_pow ..)
    (flies_next i)
  have c := z.fliesB_add fly (z.fliesB_neg t)
  rw [q, show C + z.liftPow p z.n (f (i+1)) + -(z.vert (z.powMat p z.n) * f (i+1)) = C by
    (suffices qqq0 : ∀ (capture : StationField) (capture_1 : Type) (C : @AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture)
       (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture)
       (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture)
       (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture)))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit.{1} capture))) → Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (capture_2 : Finite.{1} capture_1) {p : Nat.Primes} (capture_3 : Nat) (f : Nat → @AlgEquiv.{0, 0, 0} Rat
       (StationField.K capture) (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture))
       (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture)
       (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) → Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (i : Nat)
       (capture_4 : Finite.{1} capture_1), @Eq.{1} (@AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture)
       (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture)
       (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture)
       (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture)))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit.{1} capture))) → Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@HAdd.hAdd.{0, 0, 0} (@AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun
       (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) → Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun
       (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) → Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun
       (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) → Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@instHAdd.{0} (@AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun
       (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) → Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@Pi.instAdd.{0, 0} (@AlgEquiv.{0, 0, 0} Rat (StationField.K capture)
       (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture)
       (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun
       (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture)))) (fun (a : @AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture)
       (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture)
       (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture)
       (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture)))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit.{1} capture)))) => Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) fun (i : @AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun
       (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture)))) => @Matrix.add.{0, 0, 0} capture_1 capture_1 (StationField.K capture) (@Distrib.toAdd.{0} (StationField.K capture) (@instDistribOfSemiring.{0} (StationField.K capture)
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))))))
       (@HAdd.hAdd.{0, 0, 0} (@AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture))
       (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture)
       (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) → Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@AlgEquiv.{0, 0, 0} Rat
       (StationField.K capture) (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture))
       (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture)
       (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) → Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@AlgEquiv.{0, 0, 0} Rat
       (StationField.K capture) (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture))
       (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture)
       (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) → Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture))
       (@instHAdd.{0} (@AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture))
       (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture)
       (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) → Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture))
       (@Pi.instAdd.{0, 0} (@AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture))
       (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture)
       (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture)))) (fun (a : @AlgEquiv.{0, 0, 0} Rat (StationField.K capture)
       (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture)
       (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun
       (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture)))) => Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) fun (i : @AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun
       (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture)))) => @Matrix.add.{0, 0, 0} capture_1 capture_1 (StationField.K capture) (@Distrib.toAdd.{0} (StationField.K capture) (@instDistribOfSemiring.{0} (StationField.K capture)
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))))))) C
       (@HMul.hMul.{0, 0, 0} (@AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture))
       (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture)
       (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) → Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@AlgEquiv.{0, 0, 0} Rat
       (StationField.K capture) (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture))
       (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture)
       (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) → Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@AlgEquiv.{0, 0, 0} Rat
       (StationField.K capture) (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture))
       (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture)
       (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) → Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture))
       (@instHMul.{0} (@AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture))
       (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture)
       (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) → Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture))
       (@Pi.instMul.{0, 0} (@AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture))
       (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture)
       (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture)))) (fun (a : @AlgEquiv.{0, 0, 0} Rat (StationField.K capture)
       (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture)
       (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun
       (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture)))) => Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) fun (i_1 : @AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun
       (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture)))) => @Matrix.instMulOfFintypeOfAddCommMonoid.{0, 0} capture_1 (StationField.K capture) (@Fintype.ofFinite.{0} capture_1
       (NF.instMulElArrMatOfHFinite._proof_1.{0, 0} (@Sigma.mk.{1, 0} (@Sigma.{1, 0} (@Subtype.{2} (@Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) =>
       Type) => Type) fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField) fun
       (ρ : @Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) =>
       Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField) => Finite.{1} ρ.1.2) fun (ρ : @Subtype.{2} (@Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun
       (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField)
       fun (ρ : @Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) =>
       Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField) => Finite.{1} ρ.1.2) => ρ.1.1.1.2 → Matrix.{0, 0, 0} ρ.1.1.2 ρ.1.1.2 (StationField.K ρ.1.2)) (fun
       (ρ : @Sigma.{1, 0} (@Subtype.{2} (@Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun
       (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField) fun (ρ : @Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun
       (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) =>
       Type) => Type) => StationField) => Finite.{1} ρ.1.2) fun (ρ : @Subtype.{2} (@Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun
       (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField) fun (ρ : @Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun
       (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) =>
       Type) => Type) => StationField) => Finite.{1} ρ.1.2) => ρ.1.1.1.2 → Matrix.{0, 0, 0} ρ.1.1.2 ρ.1.1.2 (StationField.K ρ.1.2)) => ρ.1.1.1.1.2 → Matrix.{0, 0, 0} ρ.1.1.1.2 ρ.1.1.1.2 (StationField.K ρ.1.1.2))
       (@Sigma.mk.{1, 0} (@Subtype.{2} (@Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun
       (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField) fun (ρ : @Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun
       (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) =>
       Type) => Type) => StationField) => Finite.{1} ρ.1.2) (fun (ρ : @Subtype.{2} (@Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type)
       fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField) fun (ρ : @Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun
       (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) =>
       Type) => Type) => StationField) => Finite.{1} ρ.1.2) => ρ.1.1.1.2 → Matrix.{0, 0, 0} ρ.1.1.2 ρ.1.1.2 (StationField.K ρ.1.2)) (@Subtype.mk.{2} (@Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun
       (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField)
       (fun (ρ : @Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun
       (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField) => Finite.{1} ρ.1.2) (@Sigma.mk.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun
       (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) (fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField)
       (@Sigma.mk.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       Type) PUnit.unit.{1} (@AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture))
       (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture)
       (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))))) capture_1) capture) capture_2) fun (x : @AlgEquiv.{0, 0, 0} Rat (StationField.K capture)
       (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture)
       (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (Params.vert._proof_2 (@Sigma.mk.{1, 0} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun
       (ρ : PUnit.{1}) => StationField) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) (fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) fun
       (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) => Matrix.{0, 0, 0} ρ.2 ρ.2 (StationField.K ρ.1.2)) (@Sigma.mk.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) (fun
       (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture) capture_1) (@HSMul.hSMul.{0, 0, 0} (StationField.K capture)
       (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@instHSMul.{0, 0} (StationField.K capture) (Matrix.{0, 0, 0} capture_1 capture_1
       (StationField.K capture)) (@Matrix.smul.{0, 0, 0, 0} capture_1 capture_1 (StationField.K capture) (StationField.K capture) (@instSMulOfMul.{0} (StationField.K capture) (@Distrib.toMul.{0} (StationField.K capture)
       (@instDistribOfSemiring.{0} (StationField.K capture) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture)
       (StationField.field capture))))))))) (@HPow.hPow.{0, 0, 0} (StationField.K capture) Int (StationField.K capture) (@instHPow.{0, 0} (StationField.K capture) Int (@ZPow.toPow.{0} (StationField.K capture)
       (@DivInvMonoid.toZPow.{0} (StationField.K capture) (@DivisionRing.toDivInvMonoid.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture))))))
       (@Nat.cast.{0} (StationField.K capture) (@AddMonoidWithOne.toNatCast.{0} (StationField.K capture) (@AddGroupWithOne.toAddMonoidWithOne.{0} (StationField.K capture) (@Ring.toAddGroupWithOne.{0} (StationField.K capture)
       (@DivisionRing.toRing.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)))))) (@Subtype.val.{1} Nat (fun (p : Nat) => Nat.Prime p) p))
       (@Nat.cast.{0} Int instNatCastInt capture_3)) (@OfNat.ofNat.{0} (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (nat_lit 1) (@One.toOfNat1.{0} (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture))
       (@Matrix.one.{0, 0} capture_1 (StationField.K capture) (fun (a b : capture_1) => Classical.propDecidable (@Eq.{1} capture_1 a b)) (@MulZeroClass.toZero.{0} (StationField.K capture)
       (@instMulZeroClassOfSemiring.{0} (StationField.K capture) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture)
       (StationField.field capture)))))) (@AddMonoidWithOne.toOne.{0} (StationField.K capture) (@AddGroupWithOne.toAddMonoidWithOne.{0} (StationField.K capture) (@Ring.toAddGroupWithOne.{0} (StationField.K capture)
       (@DivisionRing.toRing.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture))))))))))))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture)
       (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (Params.vert._proof_2 (@Sigma.mk.{1, 0} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) fun
       (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) (fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) =>
       Type) => Matrix.{0, 0, 0} ρ.2 ρ.2 (StationField.K ρ.1.2)) (@Sigma.mk.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) (fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type)
       (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture) capture_1) (@HSMul.hSMul.{0, 0, 0} (StationField.K capture) (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture))
       (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@instHSMul.{0, 0} (StationField.K capture) (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@Matrix.smul.{0, 0, 0, 0} capture_1 capture_1
       (StationField.K capture) (StationField.K capture) (@instSMulOfMul.{0} (StationField.K capture) (@Distrib.toMul.{0} (StationField.K capture) (@instDistribOfSemiring.{0} (StationField.K capture)
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))))))))
       (@HPow.hPow.{0, 0, 0} (StationField.K capture) Int (StationField.K capture) (@instHPow.{0, 0} (StationField.K capture) Int (@ZPow.toPow.{0} (StationField.K capture) (@DivInvMonoid.toZPow.{0} (StationField.K capture)
       (@DivisionRing.toDivInvMonoid.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)))))) (@Nat.cast.{0} (StationField.K capture)
       (@AddMonoidWithOne.toNatCast.{0} (StationField.K capture) (@AddGroupWithOne.toAddMonoidWithOne.{0} (StationField.K capture) (@Ring.toAddGroupWithOne.{0} (StationField.K capture) (@DivisionRing.toRing.{0} (StationField.K capture)
       (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)))))) (@Subtype.val.{1} Nat (fun (p : Nat) => Nat.Prime p) p)) (@Nat.cast.{0} Int instNatCastInt capture_3))
       (@OfNat.ofNat.{0} (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (nat_lit 1) (@One.toOfNat1.{0} (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@Matrix.one.{0, 0} capture_1 (StationField.K capture)
       (fun (a b : capture_1) => Classical.propDecidable (@Eq.{1} capture_1 a b)) (@MulZeroClass.toZero.{0} (StationField.K capture) (@instMulZeroClassOfSemiring.{0} (StationField.K capture)
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))))
       (@AddMonoidWithOne.toOne.{0} (StationField.K capture) (@AddGroupWithOne.toAddMonoidWithOne.{0} (StationField.K capture) (@Ring.toAddGroupWithOne.{0} (StationField.K capture) (@DivisionRing.toRing.{0} (StationField.K capture)
       (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)))))))))))))) => @HSMul.hSMul.{0, 0, 0} (StationField.K capture) (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture))
       (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@instHSMul.{0, 0} (StationField.K capture) (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@Matrix.smul.{0, 0, 0, 0} capture_1 capture_1
       (StationField.K capture) (StationField.K capture) (@instSMulOfMul.{0} (StationField.K capture) (@Distrib.toMul.{0} (StationField.K capture) (@instDistribOfSemiring.{0} (StationField.K capture)
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))))))))
       (@HPow.hPow.{0, 0, 0} (StationField.K capture) Int (StationField.K capture) (@instHPow.{0, 0} (StationField.K capture) Int (@ZPow.toPow.{0} (StationField.K capture) (@DivInvMonoid.toZPow.{0} (StationField.K capture)
       (@DivisionRing.toDivInvMonoid.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)))))) (@Nat.cast.{0} (StationField.K capture)
       (@AddMonoidWithOne.toNatCast.{0} (StationField.K capture) (@AddGroupWithOne.toAddMonoidWithOne.{0} (StationField.K capture) (@Ring.toAddGroupWithOne.{0} (StationField.K capture) (@DivisionRing.toRing.{0} (StationField.K capture)
       (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)))))) (@Subtype.val.{1} Nat (fun (p : Nat) => Nat.Prime p) p)) (@Nat.cast.{0} Int instNatCastInt capture_3))
       (@OfNat.ofNat.{0} (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (nat_lit 1) (@One.toOfNat1.{0} (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@Matrix.one.{0, 0} capture_1 (StationField.K capture)
       (fun (a b : capture_1) => Classical.propDecidable (@Eq.{1} capture_1 a b)) (@MulZeroClass.toZero.{0} (StationField.K capture) (@instMulZeroClassOfSemiring.{0} (StationField.K capture)
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))))
       (@AddMonoidWithOne.toOne.{0} (StationField.K capture) (@AddGroupWithOne.toAddMonoidWithOne.{0} (StationField.K capture) (@Ring.toAddGroupWithOne.{0} (StationField.K capture) (@DivisionRing.toRing.{0} (StationField.K capture)
       (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)))))))))) (f (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) i (@OfNat.ofNat.{0} Nat (nat_lit 1)
       (@One.toOfNat1.{0} Nat Nat.instOne))))))) (@Distrib.toMul.{0} (StationField.K capture) (@instDistribOfSemiring.{0} (StationField.K capture) (@DivisionSemiring.toSemiring.{0} (StationField.K capture)
       (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))))) (@Semiring.toAddCommMonoid.{0} (StationField.K capture)
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))))) (fun
       (x : @AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture))
       (Params.vert._proof_2 (@Sigma.mk.{1, 0} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) (fun
       (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) => Matrix.{0, 0, 0} ρ.2 ρ.2 (StationField.K ρ.1.2))
       (@Sigma.mk.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) (fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit.{1} capture) capture_1) (@HSMul.hSMul.{0, 0, 0} (StationField.K capture) (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture))
       (@instHSMul.{0, 0} (StationField.K capture) (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@Matrix.smul.{0, 0, 0, 0} capture_1 capture_1 (StationField.K capture) (StationField.K capture)
       (@instSMulOfMul.{0} (StationField.K capture) (@Distrib.toMul.{0} (StationField.K capture) (@instDistribOfSemiring.{0} (StationField.K capture) (@DivisionSemiring.toSemiring.{0} (StationField.K capture)
       (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))))))) (@HPow.hPow.{0, 0, 0} (StationField.K capture) Int (StationField.K capture)
       (@instHPow.{0, 0} (StationField.K capture) Int (@ZPow.toPow.{0} (StationField.K capture) (@DivInvMonoid.toZPow.{0} (StationField.K capture) (@DivisionRing.toDivInvMonoid.{0} (StationField.K capture)
       (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)))))) (@Nat.cast.{0} (StationField.K capture) (@AddMonoidWithOne.toNatCast.{0} (StationField.K capture)
       (@AddGroupWithOne.toAddMonoidWithOne.{0} (StationField.K capture) (@Ring.toAddGroupWithOne.{0} (StationField.K capture) (@DivisionRing.toRing.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture)
       (StationField.field capture)))))) (@Subtype.val.{1} Nat (fun (p : Nat) => Nat.Prime p) p)) (@Nat.cast.{0} Int instNatCastInt capture_3)) (@OfNat.ofNat.{0} (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (nat_lit 1)
       (@One.toOfNat1.{0} (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@Matrix.one.{0, 0} capture_1 (StationField.K capture) (fun (a b : capture_1) => Classical.propDecidable (@Eq.{1} capture_1 a b))
       (@MulZeroClass.toZero.{0} (StationField.K capture) (@instMulZeroClassOfSemiring.{0} (StationField.K capture) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))))) (@AddMonoidWithOne.toOne.{0} (StationField.K capture) (@AddGroupWithOne.toAddMonoidWithOne.{0} (StationField.K capture)
       (@Ring.toAddGroupWithOne.{0} (StationField.K capture) (@DivisionRing.toRing.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)))))))))))))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (Params.vert._proof_2 (@Sigma.mk.{1, 0} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun
       (ρ : PUnit.{1}) => StationField) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) (fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) fun
       (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) => Matrix.{0, 0, 0} ρ.2 ρ.2 (StationField.K ρ.1.2)) (@Sigma.mk.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) (fun
       (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture) capture_1) (@HSMul.hSMul.{0, 0, 0} (StationField.K capture)
       (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@instHSMul.{0, 0} (StationField.K capture) (Matrix.{0, 0, 0} capture_1 capture_1
       (StationField.K capture)) (@Matrix.smul.{0, 0, 0, 0} capture_1 capture_1 (StationField.K capture) (StationField.K capture) (@instSMulOfMul.{0} (StationField.K capture) (@Distrib.toMul.{0} (StationField.K capture)
       (@instDistribOfSemiring.{0} (StationField.K capture) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture)
       (StationField.field capture))))))))) (@HPow.hPow.{0, 0, 0} (StationField.K capture) Int (StationField.K capture) (@instHPow.{0, 0} (StationField.K capture) Int (@ZPow.toPow.{0} (StationField.K capture)
       (@DivInvMonoid.toZPow.{0} (StationField.K capture) (@DivisionRing.toDivInvMonoid.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture))))))
       (@Nat.cast.{0} (StationField.K capture) (@AddMonoidWithOne.toNatCast.{0} (StationField.K capture) (@AddGroupWithOne.toAddMonoidWithOne.{0} (StationField.K capture) (@Ring.toAddGroupWithOne.{0} (StationField.K capture)
       (@DivisionRing.toRing.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)))))) (@Subtype.val.{1} Nat (fun (p : Nat) => Nat.Prime p) p))
       (@Nat.cast.{0} Int instNatCastInt capture_3)) (@OfNat.ofNat.{0} (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (nat_lit 1) (@One.toOfNat1.{0} (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture))
       (@Matrix.one.{0, 0} capture_1 (StationField.K capture) (fun (a b : capture_1) => Classical.propDecidable (@Eq.{1} capture_1 a b)) (@MulZeroClass.toZero.{0} (StationField.K capture)
       (@instMulZeroClassOfSemiring.{0} (StationField.K capture) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture)
       (StationField.field capture)))))) (@AddMonoidWithOne.toOne.{0} (StationField.K capture) (@AddGroupWithOne.toAddMonoidWithOne.{0} (StationField.K capture) (@Ring.toAddGroupWithOne.{0} (StationField.K capture)
       (@DivisionRing.toRing.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)))))))))))))) => @HSMul.hSMul.{0, 0, 0} (StationField.K capture) (Matrix.{0, 0, 0} capture_1 capture_1
       (StationField.K capture)) (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@instHSMul.{0, 0} (StationField.K capture) (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture))
       (@Matrix.smul.{0, 0, 0, 0} capture_1 capture_1 (StationField.K capture) (StationField.K capture) (@instSMulOfMul.{0} (StationField.K capture) (@Distrib.toMul.{0} (StationField.K capture)
       (@instDistribOfSemiring.{0} (StationField.K capture) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture)
       (StationField.field capture))))))))) (@HPow.hPow.{0, 0, 0} (StationField.K capture) Int (StationField.K capture) (@instHPow.{0, 0} (StationField.K capture) Int (@ZPow.toPow.{0} (StationField.K capture)
       (@DivInvMonoid.toZPow.{0} (StationField.K capture) (@DivisionRing.toDivInvMonoid.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture))))))
       (@Nat.cast.{0} (StationField.K capture) (@AddMonoidWithOne.toNatCast.{0} (StationField.K capture) (@AddGroupWithOne.toAddMonoidWithOne.{0} (StationField.K capture) (@Ring.toAddGroupWithOne.{0} (StationField.K capture)
       (@DivisionRing.toRing.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)))))) (@Subtype.val.{1} Nat (fun (p : Nat) => Nat.Prime p) p))
       (@Nat.cast.{0} Int instNatCastInt capture_3)) (@OfNat.ofNat.{0} (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (nat_lit 1) (@One.toOfNat1.{0} (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture))
       (@Matrix.one.{0, 0} capture_1 (StationField.K capture) (fun (a b : capture_1) => Classical.propDecidable (@Eq.{1} capture_1 a b)) (@MulZeroClass.toZero.{0} (StationField.K capture)
       (@instMulZeroClassOfSemiring.{0} (StationField.K capture) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture)
       (StationField.field capture)))))) (@AddMonoidWithOne.toOne.{0} (StationField.K capture) (@AddGroupWithOne.toAddMonoidWithOne.{0} (StationField.K capture) (@Ring.toAddGroupWithOne.{0} (StationField.K capture)
       (@DivisionRing.toRing.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)))))))))) (f (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) i (@OfNat.ofNat.{0} Nat
       (nat_lit 1) (@One.toOfNat1.{0} Nat Nat.instOne)))))) (@Neg.neg.{0} (@AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture)
       (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture)
       (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture)
       (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture)))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit.{1} capture))) → Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@Pi.instNeg.{0, 0} (@AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun
       (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture)))) (fun (a : @AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture)
       (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture)
       (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture)
       (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture)))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit.{1} capture)))) => Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) fun (i : @AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun
       (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture)))) => @Matrix.neg.{0, 0, 0} capture_1 capture_1 (StationField.K capture) (@NegZeroClass.toNeg.{0} (StationField.K capture)
       (@SubNegZeroMonoid.toNegZeroClass.{0} (StationField.K capture) (@SubtractionMonoid.toSubNegZeroMonoid.{0} (StationField.K capture) (@SubtractionCommMonoid.toSubtractionMonoid.{0} (StationField.K capture)
       (@AddCommGroup.toDivisionAddCommMonoid.{0} (StationField.K capture) (@Ring.toAddCommGroup.{0} (StationField.K capture) (@DivisionRing.toRing.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture)
       (StationField.field capture)))))))))) (@HMul.hMul.{0, 0, 0} (@AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture)
       (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture)
       (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture)
       (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture)))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit.{1} capture))) → Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun
       (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) → Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun
       (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) → Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@instHMul.{0} (@AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun
       (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) → Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@Pi.instMul.{0, 0} (@AlgEquiv.{0, 0, 0} Rat (StationField.K capture)
       (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture)
       (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun
       (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture)))) (fun (a : @AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture)
       (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture)
       (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture)
       (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture)))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit.{1} capture)))) => Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) fun (i_1 : @AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun
       (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture)))) => @Matrix.instMulOfFintypeOfAddCommMonoid.{0, 0} capture_1 (StationField.K capture) (@Fintype.ofFinite.{0} capture_1
       (NF.instMulElArrMatOfHFinite._proof_1.{0, 0} (@Sigma.mk.{1, 0} (@Sigma.{1, 0} (@Subtype.{2} (@Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) =>
       Type) => Type) fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField) fun
       (ρ : @Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) =>
       Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField) => Finite.{1} ρ.1.2) fun (ρ : @Subtype.{2} (@Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun
       (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField)
       fun (ρ : @Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) =>
       Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField) => Finite.{1} ρ.1.2) => ρ.1.1.1.2 → Matrix.{0, 0, 0} ρ.1.1.2 ρ.1.1.2 (StationField.K ρ.1.2)) (fun
       (ρ : @Sigma.{1, 0} (@Subtype.{2} (@Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun
       (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField) fun (ρ : @Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun
       (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) =>
       Type) => Type) => StationField) => Finite.{1} ρ.1.2) fun (ρ : @Subtype.{2} (@Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun
       (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField) fun (ρ : @Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun
       (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) =>
       Type) => Type) => StationField) => Finite.{1} ρ.1.2) => ρ.1.1.1.2 → Matrix.{0, 0, 0} ρ.1.1.2 ρ.1.1.2 (StationField.K ρ.1.2)) => ρ.1.1.1.1.2 → Matrix.{0, 0, 0} ρ.1.1.1.2 ρ.1.1.1.2 (StationField.K ρ.1.1.2))
       (@Sigma.mk.{1, 0} (@Subtype.{2} (@Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun
       (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField) fun (ρ : @Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun
       (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) =>
       Type) => Type) => StationField) => Finite.{1} ρ.1.2) (fun (ρ : @Subtype.{2} (@Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type)
       fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField) fun (ρ : @Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun
       (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) =>
       Type) => Type) => StationField) => Finite.{1} ρ.1.2) => ρ.1.1.1.2 → Matrix.{0, 0, 0} ρ.1.1.2 ρ.1.1.2 (StationField.K ρ.1.2)) (@Subtype.mk.{2} (@Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun
       (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField)
       (fun (ρ : @Sigma.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun
       (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField) => Finite.{1} ρ.1.2) (@Sigma.mk.{1, 1} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun
       (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) (fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => StationField)
       (@Sigma.mk.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       Type) PUnit.unit.{1} (@AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture))
       (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture)
       (StationField.field capture)) (NF.Gal._proof_1 (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture))))) capture_1) capture) capture_4) fun (x : @AlgEquiv.{0, 0, 0} Rat (StationField.K capture)
       (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture)
       (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (Params.vert._proof_2 (@Sigma.mk.{1, 0} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun
       (ρ : PUnit.{1}) => StationField) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) (fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) fun
       (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) => Matrix.{0, 0, 0} ρ.2 ρ.2 (StationField.K ρ.1.2)) (@Sigma.mk.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) (fun
       (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture) capture_1) (@HSMul.hSMul.{0, 0, 0} (StationField.K capture)
       (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@instHSMul.{0, 0} (StationField.K capture) (Matrix.{0, 0, 0} capture_1 capture_1
       (StationField.K capture)) (@Matrix.smul.{0, 0, 0, 0} capture_1 capture_1 (StationField.K capture) (StationField.K capture) (@instSMulOfMul.{0} (StationField.K capture) (@Distrib.toMul.{0} (StationField.K capture)
       (@instDistribOfSemiring.{0} (StationField.K capture) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture)
       (StationField.field capture))))))))) (@HPow.hPow.{0, 0, 0} (StationField.K capture) Int (StationField.K capture) (@instHPow.{0, 0} (StationField.K capture) Int (@ZPow.toPow.{0} (StationField.K capture)
       (@DivInvMonoid.toZPow.{0} (StationField.K capture) (@DivisionRing.toDivInvMonoid.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture))))))
       (@Nat.cast.{0} (StationField.K capture) (@AddMonoidWithOne.toNatCast.{0} (StationField.K capture) (@AddGroupWithOne.toAddMonoidWithOne.{0} (StationField.K capture) (@Ring.toAddGroupWithOne.{0} (StationField.K capture)
       (@DivisionRing.toRing.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)))))) (@Subtype.val.{1} Nat (fun (p : Nat) => Nat.Prime p) p))
       (@Nat.cast.{0} Int instNatCastInt capture_3)) (@OfNat.ofNat.{0} (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (nat_lit 1) (@One.toOfNat1.{0} (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture))
       (@Matrix.one.{0, 0} capture_1 (StationField.K capture) (fun (a b : capture_1) => Classical.propDecidable (@Eq.{1} capture_1 a b)) (@MulZeroClass.toZero.{0} (StationField.K capture)
       (@instMulZeroClassOfSemiring.{0} (StationField.K capture) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture)
       (StationField.field capture)))))) (@AddMonoidWithOne.toOne.{0} (StationField.K capture) (@AddGroupWithOne.toAddMonoidWithOne.{0} (StationField.K capture) (@Ring.toAddGroupWithOne.{0} (StationField.K capture)
       (@DivisionRing.toRing.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture))))))))))))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture)
       (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (Params.vert._proof_2 (@Sigma.mk.{1, 0} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) fun
       (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) (fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) =>
       Type) => Matrix.{0, 0, 0} ρ.2 ρ.2 (StationField.K ρ.1.2)) (@Sigma.mk.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) (fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type)
       (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture) capture_1) (@HSMul.hSMul.{0, 0, 0} (StationField.K capture) (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture))
       (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@instHSMul.{0, 0} (StationField.K capture) (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@Matrix.smul.{0, 0, 0, 0} capture_1 capture_1
       (StationField.K capture) (StationField.K capture) (@instSMulOfMul.{0} (StationField.K capture) (@Distrib.toMul.{0} (StationField.K capture) (@instDistribOfSemiring.{0} (StationField.K capture)
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))))))))
       (@HPow.hPow.{0, 0, 0} (StationField.K capture) Int (StationField.K capture) (@instHPow.{0, 0} (StationField.K capture) Int (@ZPow.toPow.{0} (StationField.K capture) (@DivInvMonoid.toZPow.{0} (StationField.K capture)
       (@DivisionRing.toDivInvMonoid.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)))))) (@Nat.cast.{0} (StationField.K capture)
       (@AddMonoidWithOne.toNatCast.{0} (StationField.K capture) (@AddGroupWithOne.toAddMonoidWithOne.{0} (StationField.K capture) (@Ring.toAddGroupWithOne.{0} (StationField.K capture) (@DivisionRing.toRing.{0} (StationField.K capture)
       (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)))))) (@Subtype.val.{1} Nat (fun (p : Nat) => Nat.Prime p) p)) (@Nat.cast.{0} Int instNatCastInt capture_3))
       (@OfNat.ofNat.{0} (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (nat_lit 1) (@One.toOfNat1.{0} (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@Matrix.one.{0, 0} capture_1 (StationField.K capture)
       (fun (a b : capture_1) => Classical.propDecidable (@Eq.{1} capture_1 a b)) (@MulZeroClass.toZero.{0} (StationField.K capture) (@instMulZeroClassOfSemiring.{0} (StationField.K capture)
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))))
       (@AddMonoidWithOne.toOne.{0} (StationField.K capture) (@AddGroupWithOne.toAddMonoidWithOne.{0} (StationField.K capture) (@Ring.toAddGroupWithOne.{0} (StationField.K capture) (@DivisionRing.toRing.{0} (StationField.K capture)
       (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)))))))))))))) => @HSMul.hSMul.{0, 0, 0} (StationField.K capture) (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture))
       (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@instHSMul.{0, 0} (StationField.K capture) (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@Matrix.smul.{0, 0, 0, 0} capture_1 capture_1
       (StationField.K capture) (StationField.K capture) (@instSMulOfMul.{0} (StationField.K capture) (@Distrib.toMul.{0} (StationField.K capture) (@instDistribOfSemiring.{0} (StationField.K capture)
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))))))))
       (@HPow.hPow.{0, 0, 0} (StationField.K capture) Int (StationField.K capture) (@instHPow.{0, 0} (StationField.K capture) Int (@ZPow.toPow.{0} (StationField.K capture) (@DivInvMonoid.toZPow.{0} (StationField.K capture)
       (@DivisionRing.toDivInvMonoid.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)))))) (@Nat.cast.{0} (StationField.K capture)
       (@AddMonoidWithOne.toNatCast.{0} (StationField.K capture) (@AddGroupWithOne.toAddMonoidWithOne.{0} (StationField.K capture) (@Ring.toAddGroupWithOne.{0} (StationField.K capture) (@DivisionRing.toRing.{0} (StationField.K capture)
       (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)))))) (@Subtype.val.{1} Nat (fun (p : Nat) => Nat.Prime p) p)) (@Nat.cast.{0} Int instNatCastInt capture_3))
       (@OfNat.ofNat.{0} (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (nat_lit 1) (@One.toOfNat1.{0} (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@Matrix.one.{0, 0} capture_1 (StationField.K capture)
       (fun (a b : capture_1) => Classical.propDecidable (@Eq.{1} capture_1 a b)) (@MulZeroClass.toZero.{0} (StationField.K capture) (@instMulZeroClassOfSemiring.{0} (StationField.K capture)
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))))
       (@AddMonoidWithOne.toOne.{0} (StationField.K capture) (@AddGroupWithOne.toAddMonoidWithOne.{0} (StationField.K capture) (@Ring.toAddGroupWithOne.{0} (StationField.K capture) (@DivisionRing.toRing.{0} (StationField.K capture)
       (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)))))))))) (f (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) i (@OfNat.ofNat.{0} Nat (nat_lit 1)
       (@One.toOfNat1.{0} Nat Nat.instOne))))))) (@Distrib.toMul.{0} (StationField.K capture) (@instDistribOfSemiring.{0} (StationField.K capture) (@DivisionSemiring.toSemiring.{0} (StationField.K capture)
       (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))))) (@Semiring.toAddCommMonoid.{0} (StationField.K capture)
       (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))))) (fun
       (x : @AlgEquiv.{0, 0, 0} Rat (StationField.K capture) (StationField.K capture) Rat.commSemiring (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))) (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture))
       (Params.vert._proof_2 (@Sigma.mk.{1, 0} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) (fun
       (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) => Matrix.{0, 0, 0} ρ.2 ρ.2 (StationField.K ρ.1.2))
       (@Sigma.mk.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) (fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit.{1} capture) capture_1) (@HSMul.hSMul.{0, 0, 0} (StationField.K capture) (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture))
       (@instHSMul.{0, 0} (StationField.K capture) (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@Matrix.smul.{0, 0, 0, 0} capture_1 capture_1 (StationField.K capture) (StationField.K capture)
       (@instSMulOfMul.{0} (StationField.K capture) (@Distrib.toMul.{0} (StationField.K capture) (@instDistribOfSemiring.{0} (StationField.K capture) (@DivisionSemiring.toSemiring.{0} (StationField.K capture)
       (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture))))))))) (@HPow.hPow.{0, 0, 0} (StationField.K capture) Int (StationField.K capture)
       (@instHPow.{0, 0} (StationField.K capture) Int (@ZPow.toPow.{0} (StationField.K capture) (@DivInvMonoid.toZPow.{0} (StationField.K capture) (@DivisionRing.toDivInvMonoid.{0} (StationField.K capture)
       (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)))))) (@Nat.cast.{0} (StationField.K capture) (@AddMonoidWithOne.toNatCast.{0} (StationField.K capture)
       (@AddGroupWithOne.toAddMonoidWithOne.{0} (StationField.K capture) (@Ring.toAddGroupWithOne.{0} (StationField.K capture) (@DivisionRing.toRing.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture)
       (StationField.field capture)))))) (@Subtype.val.{1} Nat (fun (p : Nat) => Nat.Prime p) p)) (@Nat.cast.{0} Int instNatCastInt capture_3)) (@OfNat.ofNat.{0} (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (nat_lit 1)
       (@One.toOfNat1.{0} (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@Matrix.one.{0, 0} capture_1 (StationField.K capture) (fun (a b : capture_1) => Classical.propDecidable (@Eq.{1} capture_1 a b))
       (@MulZeroClass.toZero.{0} (StationField.K capture) (@instMulZeroClassOfSemiring.{0} (StationField.K capture) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture)
       (@Field.toSemifield.{0} (StationField.K capture) (StationField.field capture)))))) (@AddMonoidWithOne.toOne.{0} (StationField.K capture) (@AddGroupWithOne.toAddMonoidWithOne.{0} (StationField.K capture)
       (@Ring.toAddGroupWithOne.{0} (StationField.K capture) (@DivisionRing.toRing.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)))))))))))))
       (@DivisionRing.toRatAlgebra.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)) (Params.vert._proof_2 (@Sigma.mk.{1, 0} (@Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun
       (ρ : PUnit.{1}) => StationField) fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) (fun (ρ : @Sigma.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) fun
       (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) => Matrix.{0, 0, 0} ρ.2 ρ.2 (StationField.K ρ.1.2)) (@Sigma.mk.{1, 1} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) (fun
       (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit.{1} capture) capture_1) (@HSMul.hSMul.{0, 0, 0} (StationField.K capture)
       (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@instHSMul.{0, 0} (StationField.K capture) (Matrix.{0, 0, 0} capture_1 capture_1
       (StationField.K capture)) (@Matrix.smul.{0, 0, 0, 0} capture_1 capture_1 (StationField.K capture) (StationField.K capture) (@instSMulOfMul.{0} (StationField.K capture) (@Distrib.toMul.{0} (StationField.K capture)
       (@instDistribOfSemiring.{0} (StationField.K capture) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture)
       (StationField.field capture))))))))) (@HPow.hPow.{0, 0, 0} (StationField.K capture) Int (StationField.K capture) (@instHPow.{0, 0} (StationField.K capture) Int (@ZPow.toPow.{0} (StationField.K capture)
       (@DivInvMonoid.toZPow.{0} (StationField.K capture) (@DivisionRing.toDivInvMonoid.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture))))))
       (@Nat.cast.{0} (StationField.K capture) (@AddMonoidWithOne.toNatCast.{0} (StationField.K capture) (@AddGroupWithOne.toAddMonoidWithOne.{0} (StationField.K capture) (@Ring.toAddGroupWithOne.{0} (StationField.K capture)
       (@DivisionRing.toRing.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)))))) (@Subtype.val.{1} Nat (fun (p : Nat) => Nat.Prime p) p))
       (@Nat.cast.{0} Int instNatCastInt capture_3)) (@OfNat.ofNat.{0} (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (nat_lit 1) (@One.toOfNat1.{0} (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture))
       (@Matrix.one.{0, 0} capture_1 (StationField.K capture) (fun (a b : capture_1) => Classical.propDecidable (@Eq.{1} capture_1 a b)) (@MulZeroClass.toZero.{0} (StationField.K capture)
       (@instMulZeroClassOfSemiring.{0} (StationField.K capture) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture)
       (StationField.field capture)))))) (@AddMonoidWithOne.toOne.{0} (StationField.K capture) (@AddGroupWithOne.toAddMonoidWithOne.{0} (StationField.K capture) (@Ring.toAddGroupWithOne.{0} (StationField.K capture)
       (@DivisionRing.toRing.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)))))))))))))) => @HSMul.hSMul.{0, 0, 0} (StationField.K capture) (Matrix.{0, 0, 0} capture_1 capture_1
       (StationField.K capture)) (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (@instHSMul.{0, 0} (StationField.K capture) (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture))
       (@Matrix.smul.{0, 0, 0, 0} capture_1 capture_1 (StationField.K capture) (StationField.K capture) (@instSMulOfMul.{0} (StationField.K capture) (@Distrib.toMul.{0} (StationField.K capture)
       (@instDistribOfSemiring.{0} (StationField.K capture) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture)
       (StationField.field capture))))))))) (@HPow.hPow.{0, 0, 0} (StationField.K capture) Int (StationField.K capture) (@instHPow.{0, 0} (StationField.K capture) Int (@ZPow.toPow.{0} (StationField.K capture)
       (@DivInvMonoid.toZPow.{0} (StationField.K capture) (@DivisionRing.toDivInvMonoid.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture))))))
       (@Nat.cast.{0} (StationField.K capture) (@AddMonoidWithOne.toNatCast.{0} (StationField.K capture) (@AddGroupWithOne.toAddMonoidWithOne.{0} (StationField.K capture) (@Ring.toAddGroupWithOne.{0} (StationField.K capture)
       (@DivisionRing.toRing.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)))))) (@Subtype.val.{1} Nat (fun (p : Nat) => Nat.Prime p) p))
       (@Nat.cast.{0} Int instNatCastInt capture_3)) (@OfNat.ofNat.{0} (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture)) (nat_lit 1) (@One.toOfNat1.{0} (Matrix.{0, 0, 0} capture_1 capture_1 (StationField.K capture))
       (@Matrix.one.{0, 0} capture_1 (StationField.K capture) (fun (a b : capture_1) => Classical.propDecidable (@Eq.{1} capture_1 a b)) (@MulZeroClass.toZero.{0} (StationField.K capture)
       (@instMulZeroClassOfSemiring.{0} (StationField.K capture) (@DivisionSemiring.toSemiring.{0} (StationField.K capture) (@Semifield.toDivisionSemiring.{0} (StationField.K capture) (@Field.toSemifield.{0} (StationField.K capture)
       (StationField.field capture)))))) (@AddMonoidWithOne.toOne.{0} (StationField.K capture) (@AddGroupWithOne.toAddMonoidWithOne.{0} (StationField.K capture) (@Ring.toAddGroupWithOne.{0} (StationField.K capture)
       (@DivisionRing.toRing.{0} (StationField.K capture) (@Field.toDivisionRing.{0} (StationField.K capture) (StationField.field capture)))))))))) (f (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) i (@OfNat.ofNat.{0} Nat
       (nat_lit 1) (@One.toOfNat1.{0} Nat Nat.instOne))))))) C from (by
        set_option backward.isDefEq.respectTransparency false in
        let qq4 := fixed StationField
        let qq5 := z.toParams
        let qq6 := qq5.k
        let qq9 := GermKit.U.standard Type
        let qq10 := qq5.toSettings
        let qq11 := qq10.L
        let qq14 := NF.Gal qq6
        let qq20 := Params.mat qq5
        let qq26 := Params.branch qq5
        let qq34 := qq10.n
        let qq50 := Arr (fixed ℕ) qq26
        let qq57 := ieval f (i + 1)
        let qq58 := Params.liftPow qq5 p qq34 qq57
        let qq59 := C + qq58
        have qq60 := Settings.finite qq10
        let qq61 : (Hy ℤ) := hnatCast qq34
        let qq62 := Params.powMat qq5 p qq61
        let qq63 := Params.vert qq5 qq62
        let qq64 := qq63 * qq57
        let qq65 := -qq64
        have qq66 := NF.instAddElArrMat._proof_1 qq6 qq14 qq11 qq59 qq65
        let qq75 := NF.mat qq6 qq11 qq11
        let qq76 := Arr qq14 qq75
        have qq78 := @NF.instMulElArrMatOfHFinite._proof_2 qq6 qq14 _ (Params.liftPow._proof_1 qq5) qq63 qq57
        let qq81 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) qq4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq9 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) qq9 Transfer.Prog.empty qq14) qq11) qq6
        let qq83 := Transfer.Prog.push PUnit.{1} (fun ρ => StationField) qq4 Transfer.Prog.empty qq6
        let qq84 := NF.K qq6
        have qq85 := Params.powMat._proof_1 qq5 p qq61
        let qq86 := Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℤ) (fun ρ => ρ.1.1.2.K) (fun ρ => Nat.cast ρ.1.2.val ^ ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ =>
          ℤ) (fixed ℤ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes qq83 p) qq61) qq84 qq85
        have qq101 := Params.liftPow._proof_1 qq5
        let qq102 := Transfer.Prog.assumeProof ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (HFinite qq11) qq81 qq101
        have qq122 := @NF.instMulElArrMatOfHFinite._proof_2 qq6 qq14 _ qq60 qq63 qq57
        let qq124 := Transfer.Prog.assumeProof ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (HFinite qq11) qq81 qq60
        have qq152 := fun (qq1 : ShelfModel.Stage) => have qq150 := (fun (qq2 : ShelfModel.Sample → StationField) (qq3 : Rep qq1 qq6 qq2) => have qq12 := (Transfer.Prog.models_push _ (fun ρ => StationField) qq4 _ qq6 _ qq2
          (@Transfer.Prog.models_empty qq1) qq3 :); have qq13 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ qq12 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq14 _ (fun i => Gal((qq2 i).K/ℚ))
          (@Transfer.Prog.models_empty qq1) qq13 :); have qq148 := (fun (qq7 : ShelfModel.Sample → Type) (qq8 : Rep qq1 qq11 qq7) => have qq16 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq11 _ qq7
          (@Transfer.Prog.models_empty qq1) qq8 :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq11 _ qq7 qq16 qq8 :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => StationField) qq4 _ qq6 _ qq2 qq17 qq3 :);
          have qq19 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ qq18 :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq20 _ (fun i => Matrix (qq7 i) (qq7 i) (qq2 i).K) qq15 qq19 :);
          have qq22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq21 :); have qq147 := (fun (qq23 : Reidx qq1) (qq24 : (i : ShelfModel.Sample) → Gal((qq2 (qq23.run i)).K/ℚ) → Matrix (qq7 (qq23.run i)) (qq7 (qq23.run i)) (qq2
          (qq23.run i)).K) (qq25 : Rep qq23.stage C qq24) => have qq27 := (Transfer.tr_fact (IsHFinite qq11) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq9 _ qq11 _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx qq1 qq9 _ _ qq7 qq8 qq23))) :); have qq145 := (fun (qq28 : Reidx qq23.stage) (qq29 : ∀ (i : ShelfModel.Sample), Finite (qq7 (qq23.run (qq28.run i)))) => have qq35 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _
          (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty qq28.stage) (@Transfer.tr_std qq28.stage Type ℕ) :); have qq36 := (Transfer.Prog.models_push _ (fun ρ => StationField) qq4 _ qq6 _ (fun i => qq2 (qq23.run (qq28.run i)))
          (@Transfer.Prog.models_empty qq28.stage) (@Rep.reidx _ qq4 _ _ _ (@Rep.reidx qq1 qq4 _ _ qq2 qq3 qq23) qq28) :); have qq37 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ qq36 :);
          have qq38 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq14 _ (fun i => Gal((qq2 (qq23.run (qq28.run i))).K/ℚ)) (@Transfer.Prog.models_empty qq28.stage) qq37 :); have qq39 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) qq9 _ qq11 _ (fun i => qq7 (qq23.run (qq28.run i))) (@Transfer.Prog.models_empty qq28.stage) (@Rep.reidx _ qq9 _ _ _ (@Rep.reidx qq1 qq9 _ _ qq7 qq8 qq23) qq28) :); have qq40 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) qq9 _ qq11 _ (fun i => qq7 (qq23.run (qq28.run i))) qq39 (@Rep.reidx _ qq9 _ _ _ (@Rep.reidx qq1 qq9 _ _ qq7 qq8 qq23) qq28) :); have qq41 := (Transfer.Prog.models_push _ (fun ρ => StationField) qq4 _ qq6 _ (fun i => qq2
          (qq23.run (qq28.run i))) qq40 (@Rep.reidx _ qq4 _ _ _ (@Rep.reidx qq1 qq4 _ _ qq2 qq3 qq23) qq28) :); have qq42 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ qq41 :);
          have qq43 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq20 _ (fun i => Matrix (qq7 (qq23.run (qq28.run i))) (qq7 (qq23.run (qq28.run i))) (qq2 (qq23.run (qq28.run i))).K) qq38 qq42 :);
          have qq44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq43 :); have qq45 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq26 _ (fun i => Gal((qq2 (qq23.run (qq28.run i))).K/ℚ) → Matrix (qq7 (qq23.run
          (qq28.run i))) (qq7 (qq23.run (qq28.run i))) (qq2 (qq23.run (qq28.run i))).K) qq35 qq44 :); have qq46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq45 :); have qq143 := (fun (qq30 : ShelfModel.Sample → Nat.Primes)
          (qq31 : Rep qq28.stage p qq30) => have qq141 := (fun (qq32 : ShelfModel.Sample → ℕ) (qq33 : Rep qq28.stage qq34 qq32) => have qq140 := (fun (qq47 : Reidx qq28.stage) (qq48 : (i : ShelfModel.Sample) → ℕ → Gal((qq2 (qq23.run
          (qq28.run (qq47.run i)))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run i)))) (qq7 (qq23.run (qq28.run (qq47.run i)))) (qq2 (qq23.run (qq28.run (qq47.run i)))).K) (qq49 : Rep qq47.stage f qq48) =>
          have qq53 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq11 _ (fun i => qq7 (qq23.run (qq28.run (qq47.run i)))) (@Transfer.Prog.models_empty qq47.stage) (@Rep.reidx _ qq9 _ _ _ (@Rep.reidx _ qq9 _ _ _
          (@Rep.reidx qq1 qq9 _ _ qq7 qq8 qq23) qq28) qq47) :); have qq54 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ qq53 :); have qq138 := (fun (qq51 : ShelfModel.Sample → ℕ) (qq52 : Rep qq47.stage i qq51) =>
          have qq136 : (∀ (qq55 : Reidx qq47.stage), (∀ (i : ShelfModel.Sample), Finite (qq7 (qq23.run (qq28.run (qq47.run (qq55.run i)))))) → Transfer.Need qq55.stage ShelfModel.Stage.first (Transfer.Prog.read
            ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × (ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K)) × (ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ => ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ =>
            ρ.1.2 + ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × (ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K)) (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (Arr qq14 (NF.mat qq6 qq11 qq11))
            (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) (Arr qq14 (NF.mat qq6 qq11 qq11)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
            StationField) qq4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq9 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq9 Transfer.Prog.empty qq14) qq11) qq6) qq59) qq65) (Arr qq14
            (NF.mat qq6 qq11 qq11)) qq66 = C)) := (fun (qq55 : Reidx qq47.stage) (qq56 : ∀ (i : ShelfModel.Sample), Finite (qq7 (qq23.run (qq28.run (qq47.run (qq55.run i)))))) => let qq67 := (qq55.stage :); have qq68 := (Rep.reidx
          (@Rep.reidx _ qq4 _ _ _ (@Rep.reidx _ qq4 _ _ _ (@Rep.reidx qq1 qq4 _ _ qq2 qq3 qq23) qq28) qq47) qq55 :); have qq69 := (Transfer.Prog.models_push _ (fun ρ => StationField) qq4 _ qq6 _ (fun i => qq2 (qq23.run (qq28.run (qq47.run
          (qq55.run i))))) (@Transfer.Prog.models_empty qq67) qq68 :); have qq70 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ qq69 :); have qq71 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq14 _ (fun i => Gal((qq2
          (qq23.run (qq28.run (qq47.run (qq55.run i))))).K/ℚ)) (@Transfer.Prog.models_empty qq67) qq70 :); have qq72 := (Rep.reidx (@Rep.reidx _ qq9 _ _ _ (@Rep.reidx _ qq9 _ _ _ (@Rep.reidx qq1 qq9 _ _ qq7 qq8 qq23) qq28) qq47) qq55 :);
          have qq73 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq11 _ (fun i => qq7 (qq23.run (qq28.run (qq47.run (qq55.run i))))) qq71 qq72 :); have qq74 := (Transfer.Prog.models_push _ (fun ρ => StationField) qq4 _ qq6 _
          (fun i => qq2 (qq23.run (qq28.run (qq47.run (qq55.run i))))) qq73 qq68 :); have qq77 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) qq76 _ C _ (fun i => qq24 (qq28.run (qq47.run (qq55.run i)))) qq74
          (@Rep.reidx _ qq26 _ C _ (@Rep.reidx _ qq26 _ C _ (@Rep.reidx _ qq26 _ C qq24 qq25 qq28) qq47) qq55) :); have qq80 := (fun (qq79 : ShelfModel.Sample) => qq29 (qq47.run (qq55.run qq79)) :);
          have qq82 := (@Transfer.Prog.models_assumeProof qq67 ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) _ qq81 (Params.liftPow._proof_1 qq5) (fun i => ⟨⟨⟨PUnit.unit, Gal((qq2 (qq23.run (qq28.run
          (qq47.run (qq55.run i))))).K/ℚ)⟩, qq7 (qq23.run (qq28.run (qq47.run (qq55.run i))))⟩, qq2 (qq23.run (qq28.run (qq47.run (qq55.run i))))⟩) qq80 qq74 :); have qq87 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq34 _
          (fun i => qq32 (qq47.run (qq55.run i))) (@Transfer.Prog.models_empty qq67) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ qq32 qq33 qq47) qq55) :); have qq88 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℤ instNatCastInt qq34) _ qq87 :); have qq89 := (Transfer.Prog.models_push _ (fun ρ => StationField) qq4 _ qq5.k _ (fun i => qq2 (qq23.run (qq28.run (qq47.run (qq55.run i)))))
          (@Transfer.Prog.models_empty qq67) qq68 :); have qq90 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => qq30 (qq47.run (qq55.run i))) qq89 (Rep.reidx (Rep.reidx qq31 qq47) qq55) :);
          have qq91 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ qq61 _ (fun i => Nat.cast (qq32 (qq47.run (qq55.run i)))) qq90 qq88 :); have qq92 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq11 _ (fun i => qq7
          (qq23.run (qq28.run (qq47.run (qq55.run i))))) qq69 qq72 :); have qq93 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq11 _ (fun i => qq7 (qq23.run (qq28.run (qq47.run (qq55.run i))))) qq92 qq72 :);
          have qq94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) qq84 _ qq86 _ (fun (i : ShelfModel.Sample) => HPow.hPow (α := (qq2 (qq23.run (qq28.run (qq47.run (qq55.run i))))).K) (β := ℤ) (Nat.cast ((qq30 (qq47.run
          (qq55.run i))).val (p := fun (p : ℕ) => Nat.Prime p))) (Nat.cast (qq32 (qq47.run (qq55.run i))))) qq93 (Transfer.Prog.rep_read _ _ _ _ _ qq85 _ qq91) :); have qq95 := (Transfer.Prog.rep_read _ _ _ _ _
          (NF.instOneElMat._proof_1 qq6 qq11) _ (@Transfer.Prog.models_push qq67 _ _ qq4 _ qq6 _ _ (@Transfer.Prog.models_push qq67 (PUnit.{1}) _ qq9 _ qq11 _ _ (@Transfer.Prog.models_empty qq67) qq72) qq68) :);
          have qq96 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) qq75 _ 1 _ (fun (x123 : ShelfModel.Sample) => @OfNat.ofNat (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x123))))) (qq7 (qq23.run
          (qq28.run (qq47.run (qq55.run x123))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x123))))).K) (nat_lit 1) (@One.toOfNat1 (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x123))))) (qq7 (qq23.run (qq28.run (qq47.run
          (qq55.run x123))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x123))))).K) (@Matrix.one (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x123))))) ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x123))))).K) (fun a b =>
          Classical.propDecidable (a = b)) _ _))) qq94 qq95 :); have qq97 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 qq6 qq11 qq11 qq86 1) _ qq96 :); have qq98 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) qq9 _ qq10.L _ (fun i => qq7 (qq23.run (qq28.run (qq47.run (qq55.run i))))) qq89 qq72 :); have qq99 := (@Transfer.Prog.models_push qq67 ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) qq20
          (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) qq9 qq83 qq11) qq62 (fun i => ⟨⟨PUnit.unit, qq2 (qq23.run (qq28.run (qq47.run (qq55.run i))))⟩, qq7 (qq23.run (qq28.run (qq47.run (qq55.run i))))⟩) (fun
          (x126 : ShelfModel.Sample) => @HSMul.hSMul ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x126))))).K) (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x126))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x126))))) (qq2
          (qq23.run (qq28.run (qq47.run (qq55.run x126))))).K) (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x126))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x126))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x126))))).K) _
          (@HPow.hPow ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x126))))).K) ℤ ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x126))))).K) _ (Nat.cast (qq30 (qq47.run (qq55.run x126))).val) (Nat.cast (qq32 (qq47.run (qq55.run x126)))))
          (@OfNat.ofNat (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x126))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x126))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x126))))).K) (nat_lit 1) (@One.toOfNat1 (Matrix (qq7
          (qq23.run (qq28.run (qq47.run (qq55.run x126))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x126))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x126))))).K) (@Matrix.one (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x126)))))
          ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x126))))).K) (fun a b => Classical.propDecidable (a = b)) _ _)))) qq98 qq97 :); have qq100 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.vert._proof_1 qq5 qq62) _ qq99 :);
          have qq103 := (@Transfer.Prog.models_push qq67 ({ ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) qq76 qq102 qq63 (fun i =>
          ⟨⟨⟨⟨PUnit.unit, Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run i))))).K/ℚ)⟩, qq7 (qq23.run (qq28.run (qq47.run (qq55.run i))))⟩, qq2 (qq23.run (qq28.run (qq47.run (qq55.run i))))⟩, qq29 (qq47.run (qq55.run i))⟩) (fun
          (x130 : ShelfModel.Sample) => fun (x131 : Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x130))))).K/ℚ)) => @HSMul.hSMul ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x130))))).K) (Matrix (qq7 (qq23.run (qq28.run (qq47.run
          (qq55.run x130))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x130))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x130))))).K) (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x130))))) (qq7 (qq23.run (qq28.run (qq47.run
          (qq55.run x130))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x130))))).K) _ (@HPow.hPow ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x130))))).K) ℤ ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x130))))).K) _ (Nat.cast (qq30
          (qq47.run (qq55.run x130))).val) (Nat.cast (qq32 (qq47.run (qq55.run x130))))) (@OfNat.ofNat (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x130))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x130))))) (qq2 (qq23.run
          (qq28.run (qq47.run (qq55.run x130))))).K) (nat_lit 1) (@One.toOfNat1 (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x130))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x130))))) (qq2 (qq23.run (qq28.run (qq47.run
          (qq55.run x130))))).K) (@Matrix.one (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x130))))) ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x130))))).K) (fun a b => Classical.propDecidable (a = b)) _ _)))) qq82 qq100 :);
          have qq104 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty qq67) (@Transfer.tr_std qq67 Type ℕ) :); have qq105 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) qq9 _ qq11 _ (fun i => qq7 (qq23.run (qq28.run (qq47.run (qq55.run i))))) (@Transfer.Prog.models_empty qq67) qq72 :); have qq106 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq11 _ (fun i => qq7 (qq23.run (qq28.run
          (qq47.run (qq55.run i))))) qq105 qq72 :); have qq107 := (Transfer.Prog.models_push _ (fun ρ => StationField) qq4 _ qq6 _ (fun i => qq2 (qq23.run (qq28.run (qq47.run (qq55.run i))))) qq106 qq68 :);
          have qq108 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ qq107 :); have qq109 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq20 _ (fun i => Matrix (qq7 (qq23.run (qq28.run (qq47.run
          (qq55.run i))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run i))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run i))))).K) qq71 qq108 :); have qq110 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq109 :);
          have qq111 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq26 _ (fun i => Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run i))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run i))))) (qq7 (qq23.run (qq28.run
          (qq47.run (qq55.run i))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run i))))).K) qq104 qq110 :); have qq112 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq50 _ f _ (fun i => qq48 (qq55.run i)) qq111
          (@Rep.reidx _ qq50 _ f qq48 qq49 qq55) :); have qq113 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => qq51 (qq55.run i)) (@Transfer.Prog.models_empty qq67) (Rep.reidx qq52 qq55) :);
          have qq114 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) qq113 (@Transfer.tr_std qq67 ℕ 1) :); have qq115 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat i 1) _ qq114 :);
          have qq116 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ (i + 1) _ (fun i => qq51 (qq55.run i) + 1) qq112 qq115 :); have qq117 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) qq26 f
          (i + 1)) _ qq116 :); have qq118 := (@Transfer.Prog.models_push qq67 ((ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
          ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) qq76 (Transfer.Prog.push { ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 } (fun
          (ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) qq76 qq102 qq63) qq57 (fun (x145 : ShelfModel.Sample) => @Sigma.mk
          ({ ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (⟨⟨⟨⟨PUnit.unit, Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x145))))).K/ℚ)⟩, qq7
          (qq23.run (qq28.run (qq47.run (qq55.run x145))))⟩, qq2 (qq23.run (qq28.run (qq47.run (qq55.run x145))))⟩, qq29 (qq47.run (qq55.run x145))⟩) (fun (x146 : Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x145))))).K/ℚ)) =>
          @HSMul.hSMul ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x145))))).K) (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x145))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x145))))) (qq2 (qq23.run (qq28.run (qq47.run
          (qq55.run x145))))).K) (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x145))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x145))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x145))))).K) _ (@HPow.hPow ((qq2 (qq23.run
          (qq28.run (qq47.run (qq55.run x145))))).K) ℤ ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x145))))).K) _ (Nat.cast (qq30 (qq47.run (qq55.run x145))).val) (Nat.cast (qq32 (qq47.run (qq55.run x145))))) (@OfNat.ofNat (Matrix (qq7
          (qq23.run (qq28.run (qq47.run (qq55.run x145))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x145))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x145))))).K) (nat_lit 1) (@One.toOfNat1 (Matrix (qq7 (qq23.run (qq28.run
          (qq47.run (qq55.run x145))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x145))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x145))))).K) (@Matrix.one (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x145))))) ((qq2 (qq23.run
          (qq28.run (qq47.run (qq55.run x145))))).K) (fun a b => Classical.propDecidable (a = b)) _ _))))) (fun i => qq48 (qq55.run i) (qq51 (qq55.run i) + 1)) qq103 qq117 :); have qq119 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) qq76 _ qq58 _ (fun (x146 : ShelfModel.Sample) => @HMul.hMul (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x146))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run
          (qq55.run x146))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x146))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x146))))).K) (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x146))))).K/ℚ) → Matrix (qq7 (qq23.run
          (qq28.run (qq47.run (qq55.run x146))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x146))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x146))))).K) (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x146))))).K/ℚ) → Matrix
          (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x146))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x146))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x146))))).K) (@instHMul (Gal((qq2 (qq23.run (qq28.run (qq47.run
          (qq55.run x146))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x146))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x146))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x146))))).K) (@Pi.instMul (Gal((qq2
          (qq23.run (qq28.run (qq47.run (qq55.run x146))))).K/ℚ)) (fun a => Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x146))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x146))))) (qq2 (qq23.run (qq28.run (qq47.run
          (qq55.run x146))))).K) (fun (x147 : Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x146))))).K/ℚ)) => @Matrix.instMulOfFintypeOfAddCommMonoid (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x146))))) ((qq2 (qq23.run (qq28.run
          (qq47.run (qq55.run x146))))).K) (Fintype.ofFinite (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x146)))))) _ _))) (fun (x147 : Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x146))))).K/ℚ)) => @HSMul.hSMul ((qq2 (qq23.run
          (qq28.run (qq47.run (qq55.run x146))))).K) (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x146))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x146))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x146))))).K) (Matrix
          (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x146))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x146))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x146))))).K) _ (@HPow.hPow ((qq2 (qq23.run (qq28.run (qq47.run
          (qq55.run x146))))).K) ℤ ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x146))))).K) _ (Nat.cast (qq30 (qq47.run (qq55.run x146))).val) (Nat.cast (qq32 (qq47.run (qq55.run x146))))) (@OfNat.ofNat (Matrix (qq7 (qq23.run (qq28.run
          (qq47.run (qq55.run x146))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x146))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x146))))).K) (nat_lit 1) (@One.toOfNat1 (Matrix (qq7 (qq23.run (qq28.run (qq47.run
          (qq55.run x146))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x146))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x146))))).K) (@Matrix.one (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x146))))) ((qq2 (qq23.run (qq28.run
          (qq47.run (qq55.run x146))))).K) (fun a b => Classical.propDecidable (a = b)) _ _)))) (qq48 (qq55.run x146) (qq51 (qq55.run x146) + 1))) qq77 (Transfer.Prog.rep_read _ _ _ _ _ qq78 _ qq118) :);
          have qq120 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instAddElArrMat._proof_1 qq6 qq14 qq11 C qq58) _ qq119 :); have qq121 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) qq76 _ qq59 _ (fun
          (x148 : ShelfModel.Sample) => @HAdd.hAdd (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x148))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x148))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x148))))) (qq2
          (qq23.run (qq28.run (qq47.run (qq55.run x148))))).K) (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x148))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x148))))) (qq7 (qq23.run (qq28.run (qq47.run
          (qq55.run x148))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x148))))).K) (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x148))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x148))))) (qq7 (qq23.run
          (qq28.run (qq47.run (qq55.run x148))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x148))))).K) _ (qq24 (qq28.run (qq47.run (qq55.run x148)))) (@HMul.hMul (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x148))))).K/ℚ) → Matrix
          (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x148))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x148))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x148))))).K) (Gal((qq2 (qq23.run (qq28.run (qq47.run
          (qq55.run x148))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x148))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x148))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x148))))).K) (Gal((qq2 (qq23.run
          (qq28.run (qq47.run (qq55.run x148))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x148))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x148))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x148))))).K)
          (@instHMul (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x148))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x148))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x148))))) (qq2 (qq23.run (qq28.run (qq47.run
          (qq55.run x148))))).K) (@Pi.instMul (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x148))))).K/ℚ)) (fun a => Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x148))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x148)))))
          (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x148))))).K) (fun (x149 : Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x148))))).K/ℚ)) => @Matrix.instMulOfFintypeOfAddCommMonoid (qq7 (qq23.run (qq28.run (qq47.run
          (qq55.run x148))))) ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x148))))).K) (Fintype.ofFinite (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x148)))))) _ _))) (fun (x149 : Gal((qq2 (qq23.run (qq28.run (qq47.run
          (qq55.run x148))))).K/ℚ)) => @HSMul.hSMul ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x148))))).K) (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x148))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x148))))) (qq2
          (qq23.run (qq28.run (qq47.run (qq55.run x148))))).K) (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x148))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x148))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x148))))).K) _
          (@HPow.hPow ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x148))))).K) ℤ ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x148))))).K) _ (Nat.cast (qq30 (qq47.run (qq55.run x148))).val) (Nat.cast (qq32 (qq47.run (qq55.run x148)))))
          (@OfNat.ofNat (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x148))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x148))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x148))))).K) (nat_lit 1) (@One.toOfNat1 (Matrix (qq7
          (qq23.run (qq28.run (qq47.run (qq55.run x148))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x148))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x148))))).K) (@Matrix.one (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x148)))))
          ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x148))))).K) (fun a b => Classical.propDecidable (a = b)) _ _)))) (qq48 (qq55.run x148) (qq51 (qq55.run x148) + 1)))) qq74 qq120 :);
          have qq123 := (@Transfer.Prog.models_assumeProof qq67 ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) _ qq81 qq60 (fun i => ⟨⟨⟨PUnit.unit, Gal((qq2 (qq23.run (qq28.run (qq47.run
          (qq55.run i))))).K/ℚ)⟩, qq7 (qq23.run (qq28.run (qq47.run (qq55.run i))))⟩, qq2 (qq23.run (qq28.run (qq47.run (qq55.run i))))⟩) qq56 qq74 :); have qq125 := (@Transfer.Prog.models_push qq67
          ({ ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) qq76 qq124 qq63 (fun i => ⟨⟨⟨⟨PUnit.unit, Gal((qq2 (qq23.run (qq28.run (qq47.run
          (qq55.run i))))).K/ℚ)⟩, qq7 (qq23.run (qq28.run (qq47.run (qq55.run i))))⟩, qq2 (qq23.run (qq28.run (qq47.run (qq55.run i))))⟩, qq56 i⟩) (fun (x130 : ShelfModel.Sample) => fun (x131 : Gal((qq2 (qq23.run (qq28.run (qq47.run
          (qq55.run x130))))).K/ℚ)) => @HSMul.hSMul ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x130))))).K) (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x130))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x130))))) (qq2
          (qq23.run (qq28.run (qq47.run (qq55.run x130))))).K) (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x130))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x130))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x130))))).K) _
          (@HPow.hPow ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x130))))).K) ℤ ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x130))))).K) _ (Nat.cast (qq30 (qq47.run (qq55.run x130))).val) (Nat.cast (qq32 (qq47.run (qq55.run x130)))))
          (@OfNat.ofNat (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x130))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x130))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x130))))).K) (nat_lit 1) (@One.toOfNat1 (Matrix (qq7
          (qq23.run (qq28.run (qq47.run (qq55.run x130))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x130))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x130))))).K) (@Matrix.one (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x130)))))
          ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x130))))).K) (fun a b => Classical.propDecidable (a = b)) _ _)))) qq123 qq100 :); have qq126 := (@Transfer.Prog.models_push qq67
          ((ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ => ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) qq76
          (Transfer.Prog.push { ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 } (fun (ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) =>
          ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) qq76 qq124 qq63) qq57 (fun (x153 : ShelfModel.Sample) => @Sigma.mk ({ ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ =>
          ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (⟨⟨⟨⟨PUnit.unit, Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x153))))).K/ℚ)⟩, qq7 (qq23.run (qq28.run (qq47.run (qq55.run x153))))⟩, qq2 (qq23.run (qq28.run (qq47.run
          (qq55.run x153))))⟩, qq56 x153⟩) (fun (x154 : Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x153))))).K/ℚ)) => @HSMul.hSMul ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x153))))).K) (Matrix (qq7 (qq23.run (qq28.run (qq47.run
          (qq55.run x153))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x153))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x153))))).K) (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x153))))) (qq7 (qq23.run (qq28.run (qq47.run
          (qq55.run x153))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x153))))).K) _ (@HPow.hPow ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x153))))).K) ℤ ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x153))))).K) _ (Nat.cast (qq30
          (qq47.run (qq55.run x153))).val) (Nat.cast (qq32 (qq47.run (qq55.run x153))))) (@OfNat.ofNat (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x153))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x153))))) (qq2 (qq23.run
          (qq28.run (qq47.run (qq55.run x153))))).K) (nat_lit 1) (@One.toOfNat1 (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x153))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x153))))) (qq2 (qq23.run (qq28.run (qq47.run
          (qq55.run x153))))).K) (@Matrix.one (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x153))))) ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x153))))).K) (fun a b => Classical.propDecidable (a = b)) _ _))))) (fun i => qq48
          (qq55.run i) (qq51 (qq55.run i) + 1)) qq125 qq117 :); have qq127 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) qq76 _ qq64 _ (fun (x154 : ShelfModel.Sample) => @HMul.hMul (Gal((qq2 (qq23.run
          (qq28.run (qq47.run (qq55.run x154))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x154))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x154))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x154))))).K)
          (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x154))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x154))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x154))))) (qq2 (qq23.run (qq28.run (qq47.run
          (qq55.run x154))))).K) (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x154))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x154))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x154))))) (qq2 (qq23.run
          (qq28.run (qq47.run (qq55.run x154))))).K) (@instHMul (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x154))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x154))))) (qq7 (qq23.run (qq28.run (qq47.run
          (qq55.run x154))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x154))))).K) (@Pi.instMul (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x154))))).K/ℚ)) (fun a => Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x154)))))
          (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x154))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x154))))).K) (fun (x155 : Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x154))))).K/ℚ)) =>
          @Matrix.instMulOfFintypeOfAddCommMonoid (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x154))))) ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x154))))).K) (Fintype.ofFinite (qq7 (qq23.run (qq28.run (qq47.run
          (qq55.run x154)))))) _ _))) (fun (x155 : Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x154))))).K/ℚ)) => @HSMul.hSMul ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x154))))).K) (Matrix (qq7 (qq23.run (qq28.run (qq47.run
          (qq55.run x154))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x154))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x154))))).K) (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x154))))) (qq7 (qq23.run (qq28.run (qq47.run
          (qq55.run x154))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x154))))).K) _ (@HPow.hPow ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x154))))).K) ℤ ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x154))))).K) _ (Nat.cast (qq30
          (qq47.run (qq55.run x154))).val) (Nat.cast (qq32 (qq47.run (qq55.run x154))))) (@OfNat.ofNat (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x154))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x154))))) (qq2 (qq23.run
          (qq28.run (qq47.run (qq55.run x154))))).K) (nat_lit 1) (@One.toOfNat1 (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x154))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x154))))) (qq2 (qq23.run (qq28.run (qq47.run
          (qq55.run x154))))).K) (@Matrix.one (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x154))))) ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x154))))).K) (fun a b => Classical.propDecidable (a = b)) _ _)))) (qq48 (qq55.run x154) (qq51
          (qq55.run x154) + 1))) qq74 (Transfer.Prog.rep_read _ _ _ _ _ qq122 _ qq126) :); have qq128 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instNegElArrMat._proof_1 qq6 qq14 qq11 qq64) _ qq127 :);
          have qq129 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) qq76 _ qq65 _ (fun (x156 : ShelfModel.Sample) => @Neg.neg (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x156))))).K/ℚ) → Matrix
          (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x156))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x156))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x156))))).K) _ (@HMul.hMul (Gal((qq2 (qq23.run (qq28.run (qq47.run
          (qq55.run x156))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x156))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x156))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x156))))).K) (Gal((qq2 (qq23.run
          (qq28.run (qq47.run (qq55.run x156))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x156))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x156))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x156))))).K)
          (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x156))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x156))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x156))))) (qq2 (qq23.run (qq28.run (qq47.run
          (qq55.run x156))))).K) (@instHMul (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x156))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x156))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x156))))) (qq2
          (qq23.run (qq28.run (qq47.run (qq55.run x156))))).K) (@Pi.instMul (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x156))))).K/ℚ)) (fun a => Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x156))))) (qq7 (qq23.run (qq28.run
          (qq47.run (qq55.run x156))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x156))))).K) (fun (x157 : Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x156))))).K/ℚ)) => @Matrix.instMulOfFintypeOfAddCommMonoid (qq7 (qq23.run
          (qq28.run (qq47.run (qq55.run x156))))) ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x156))))).K) (Fintype.ofFinite (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x156)))))) _ _))) (fun (x157 : Gal((qq2 (qq23.run (qq28.run
          (qq47.run (qq55.run x156))))).K/ℚ)) => @HSMul.hSMul ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x156))))).K) (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x156))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x156)))))
          (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x156))))).K) (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x156))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x156))))) (qq2 (qq23.run (qq28.run (qq47.run
          (qq55.run x156))))).K) _ (@HPow.hPow ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x156))))).K) ℤ ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x156))))).K) _ (Nat.cast (qq30 (qq47.run (qq55.run x156))).val) (Nat.cast (qq32
          (qq47.run (qq55.run x156))))) (@OfNat.ofNat (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x156))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x156))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x156))))).K)
          (nat_lit 1) (@One.toOfNat1 (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x156))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run x156))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run x156))))).K) (@Matrix.one (qq7 (qq23.run
          (qq28.run (qq47.run (qq55.run x156))))) ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run x156))))).K) (fun a b => Classical.propDecidable (a = b)) _ _)))) (qq48 (qq55.run x156) (qq51 (qq55.run x156) + 1)))) qq121 qq128 :);
          have qq130 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ qq66 _ qq129) (@Rep.reidx _ qq26 _ C _ (@Rep.reidx _ qq26 _ C _ (@Rep.reidx _ qq26 _ C qq24 qq25 qq28) qq47) qq55) :);
          have qq134 : (∀ (qq131 : ShelfModel.Sample), @Eq (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq7 (qq23.run (qq28.run (qq47.run
            (qq55.run qq131))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K) (@HAdd.hAdd (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq7
            (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K) (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run
            (qq55.run qq131))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K) (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K/ℚ) → Matrix (qq7 (qq23.run
            (qq28.run (qq47.run (qq55.run qq131))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K) _ (@HAdd.hAdd (Gal((qq2 (qq23.run (qq28.run (qq47.run
            (qq55.run qq131))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K) (Gal((qq2 (qq23.run
            (qq28.run (qq47.run (qq55.run qq131))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K)
            (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq2 (qq23.run (qq28.run (qq47.run
            (qq55.run qq131))))).K) _ (qq24 (qq28.run (qq47.run (qq55.run qq131)))) (@HMul.hMul (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq7
            (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K) (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run
            (qq55.run qq131))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K) (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K/ℚ) → Matrix (qq7 (qq23.run
            (qq28.run (qq47.run (qq55.run qq131))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K) (@instHMul (Gal((qq2 (qq23.run (qq28.run (qq47.run
            (qq55.run qq131))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K) (@Pi.instMul (Gal((qq2
            (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K/ℚ)) (fun a => Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq2 (qq23.run (qq28.run (qq47.run
            (qq55.run qq131))))).K) (fun (x159 : Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K/ℚ)) => @Matrix.instMulOfFintypeOfAddCommMonoid (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) ((qq2 (qq23.run (qq28.run
            (qq47.run (qq55.run qq131))))).K) (Fintype.ofFinite (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131)))))) _ _))) (fun (x159 : Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K/ℚ)) => @HSMul.hSMul ((qq2 (qq23.run
            (qq28.run (qq47.run (qq55.run qq131))))).K) (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K)
            (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K) _ (@HPow.hPow ((qq2 (qq23.run (qq28.run (qq47.run
            (qq55.run qq131))))).K) ℤ ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K) _ (Nat.cast (qq30 (qq47.run (qq55.run qq131))).val) (Nat.cast (qq32 (qq47.run (qq55.run qq131))))) (@OfNat.ofNat (Matrix (qq7 (qq23.run
            (qq28.run (qq47.run (qq55.run qq131))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K) (nat_lit 1) (@One.toOfNat1 (Matrix (qq7 (qq23.run (qq28.run (qq47.run
            (qq55.run qq131))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K) (@Matrix.one (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) ((qq2 (qq23.run
            (qq28.run (qq47.run (qq55.run qq131))))).K) (fun a b => Classical.propDecidable (a = b)) _ _)))) (qq48 (qq55.run qq131) (qq51 (qq55.run qq131) + 1)))) (@Neg.neg (Gal((qq2 (qq23.run (qq28.run (qq47.run
            (qq55.run qq131))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K) _ (@HMul.hMul
            (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq2 (qq23.run (qq28.run (qq47.run
            (qq55.run qq131))))).K) (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq2 (qq23.run
            (qq28.run (qq47.run (qq55.run qq131))))).K) (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq7 (qq23.run (qq28.run (qq47.run
            (qq55.run qq131))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K) (@instHMul (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K/ℚ) → Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq7
            (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K) (@Pi.instMul (Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K/ℚ)) (fun a => Matrix (qq7 (qq23.run
            (qq28.run (qq47.run (qq55.run qq131))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K) (fun (x159 : Gal((qq2 (qq23.run (qq28.run (qq47.run
            (qq55.run qq131))))).K/ℚ)) => @Matrix.instMulOfFintypeOfAddCommMonoid (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K) (Fintype.ofFinite (qq7 (qq23.run (qq28.run
            (qq47.run (qq55.run qq131)))))) _ _))) (fun (x159 : Gal((qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K/ℚ)) => @HSMul.hSMul ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K) (Matrix (qq7 (qq23.run (qq28.run
            (qq47.run (qq55.run qq131))))) (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K) (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq7 (qq23.run
            (qq28.run (qq47.run (qq55.run qq131))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K) _ (@HPow.hPow ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K) ℤ ((qq2 (qq23.run (qq28.run (qq47.run
            (qq55.run qq131))))).K) _ (Nat.cast (qq30 (qq47.run (qq55.run qq131))).val) (Nat.cast (qq32 (qq47.run (qq55.run qq131))))) (@OfNat.ofNat (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq7 (qq23.run (qq28.run
            (qq47.run (qq55.run qq131))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K) (nat_lit 1) (@One.toOfNat1 (Matrix (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) (qq7 (qq23.run (qq28.run (qq47.run
            (qq55.run qq131))))) (qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K) (@Matrix.one (qq7 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))) ((qq2 (qq23.run (qq28.run (qq47.run (qq55.run qq131))))).K) (fun a b =>
            Classical.propDecidable (a = b)) _ _)))) (qq48 (qq55.run qq131) (qq51 (qq55.run qq131) + 1))))) (qq24 (qq28.run (qq47.run (qq55.run qq131))))) := (fun (qq131 : ShelfModel.Sample) => let qq132 := (qq47.run (qq55.run qq131) :);
          (@qqq0 (qq2 (qq23.run (qq28.run qq132))) _ (qq24 (qq28.run qq132)) (qq29 qq132) (qq30 qq132) (qq32 qq132) (qq48 (qq55.run qq131)) (qq51 (qq55.run qq131)) (qq56 qq131) :) :); (Transfer.doneBase qq67 _
          (Transfer.finish _ _ qq130 qq134) :) :); (Transfer.dischargeProof _ _ _ (id (Settings.finite qq10)) _ (Transfer.tr_fact (IsHFinite qq11) _ qq54) qq136 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std qq47.stage Type ℕ) qq138 :) :); (Transfer.discharge _ _ qq50 _ _ qq46 qq140 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq28.stage Type ℕ) qq141 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std qq28.stage Type Nat.Primes) qq143 :) :); (Transfer.dischargeProof _ _ _ (id (Params.liftPow._proof_1 qq5)) _ qq27 qq145 :) :); (Transfer.discharge _ _ qq26 _ _ qq22 qq147 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std qq1 (Type 1) Type) qq148 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) StationField) qq150 :)
        exact Transfer.doneClose _ _ qq152); clear p hp branch₂ ha stop f e j flies_next keep i C o r q fly t c; intro capture capture C capture p capture f i capture); simp] at c
  refine ⟨z.branch₂ s p C, u.fly₂_branch hs hp (z.cheap_peel hp (by (set_option backward.isDefEq.respectTransparency false in
                                                                     let qq2 := z.toParams
                                                                     let qq3 : (Hy ℤ) := hnatCast (Params.sepBill qq2 s p)
                                                                     have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let qq6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
                                                                     let qq7 : (Hy ℝ) := hintCast qq3
                                                                     let qq8 := HPrime.log p
                                                                     let qq9 := qq7 * qq8
                                                                     let qq10 := qq2.toSettings
                                                                     let qq11 : (Hy ℝ) := hnatCast qq10.n
                                                                     let qq12 := qq9 / qq11
                                                                     have qq13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                     let qq14 := 2 * (Slot.t s + 1 / qq11)
                                                                     let qq15 := qq2.k
                                                                     let qq16 := NF.diff qq15 p
                                                                     let qq17 := qq16 + qq8
                                                                     let qq18 := qq14 * qq17
                                                                     let qq20 := Tropic.Step.two qq6
                                                                     let qq21 := NF.rd qq15
                                                                     let qq22 := Scale.v qq10.h
                                                                     let qq23 := Scale.v qq10.G
                                                                     let qq24 := Tropic.Step.one qq6
                                                                     have qq25 := @Iff.mp _ (¬Tropic.Cmp qq6 qq22 qq23 qq24) (@Iff.refl _) (@And.left _ _ (@Settings.on_h qq10))
                                                                     let qq26 := Scale.v qq10.sharp
                                                                     have qq27 := Tropic.Step.cmp_link qq6 qq26 qq23 qq24 (@And.right _ _ (@Settings.on_sharp qq10)) (Tropic.Step.cmp_z _ _ _ _ qq25)
                                                                     let qq29 := Scale.v (Params.d qq2)
                                                                     let qq30 := qq7 / qq11
                                                                     let qq34 := Tropic.Op.inv qq6 2
                                                                     let qq35 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                                                     have qq36 := Tropic.Op.scaleMul _ _ _ qq35 _ _ (Tropic.Op.divRow qq6 qq24 2) (Tropic.Op.oneRow qq6)
                                                                     let qq37 := Tropic.Op.sub qq6 qq12 qq18
                                                                     let qq38 := Tropic.Op.sub qq6 qq35 qq8
                                                                     let qq39 : (Hy ℝ) := hnatCast qq10.T
                                                                     let qq40 := qq39 ^ 4
                                                                     let qq41 := Tropic.Op.inv qq6 qq11
                                                                     let qq42 := Tropic.Op.sub qq6 qq16 qq21
                                                                     let qq43 := Params.slotCap qq2
                                                                     let qq44 := Tropic.Op.sub qq6 (Slot.t s) qq43
                                                                     let qq45 := Params.floorWide qq2
                                                                     let qq46 := Tropic.Op.sub qq6 qq43 qq24
                                                                     let qq47 := HB.b (Slot.I s)
                                                                     let qq48 := Tropic.Op.sub qq6 qq47 qq43
                                                                     let qq49 := Tropic.Op.sub qq6 qq47 (HB.a (Slot.I s))
                                                                     let qq50 := 2 * Slot.a s
                                                                     let qq51 := Tropic.Op.sub qq6 qq47 qq50
                                                                     let qq52 : (Tropic.Basis qq6) := { base := 63, env := Tropic.fork qq6 19 (Tropic.fork qq6 9 (Tropic.fork qq6 4 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq37)
                                                                                                          fun h => qq18) (Tropic.fork qq6 2 (fun h => qq12) (Tropic.fork qq6 3 (fun h => qq35) fun h => qq34))) (Tropic.fork qq6 6
                                                                                                          (Tropic.fork qq6 5 (fun h => qq38) fun h => qq8) (Tropic.fork qq6 7 (fun h => qq40) (Tropic.fork qq6 8 (fun h => qq11) fun h =>
                                                                                                          qq24)))) (Tropic.fork qq6 14 (Tropic.fork qq6 11 (Tropic.fork qq6 10 (fun h => qq41) fun h => qq7) (Tropic.fork qq6 12 (fun h => qq30)
                                                                                                          (Tropic.fork qq6 13 (fun h => qq9) fun h => qq14))) (Tropic.fork qq6 16 (Tropic.fork qq6 15 (fun h => qq17) fun h => qq39)
                                                                                                          (Tropic.fork qq6 17 (fun h => qq21) (Tropic.fork qq6 18 (fun h => qq29) fun h => Tropic.Step.cost qq6 qq29))))) (Tropic.fork qq6 29
                                                                       (Tropic.fork qq6 24 (Tropic.fork qq6 21 (Tropic.fork qq6 20 (fun h => qq10.bar) fun h => qq22) (Tropic.fork qq6 22 (fun h => Tropic.Step.cost qq6 qq22)
                                                                       (Tropic.fork qq6 23 (fun h => qq23) fun h => qq16))) (Tropic.fork qq6 26 (Tropic.fork qq6 25 (fun h => qq42) fun h => qq44) (Tropic.fork qq6 27 (fun h => qq43)
                                                                       (Tropic.fork qq6 28 (fun h => Slot.t s) fun h => Tropic.Step.cost qq6 qq43)))) (Tropic.fork qq6 34 (Tropic.fork qq6 31 (Tropic.fork qq6 30 (fun h => qq45) fun h =>
                                                                       Tropic.Step.cost qq6 qq45) (Tropic.fork qq6 32 (fun h => qq46) (Tropic.fork qq6 33 (fun h => 1 / qq11) fun h => Slot.t s + 1 / qq11))) (Tropic.fork qq6 37
                                                                       (Tropic.fork qq6 35 (fun h => qq48) (Tropic.fork qq6 36 (fun h => qq47) fun h => qq49)) (Tropic.fork qq6 38 (fun h => HB.a (Slot.I s)) (Tropic.fork qq6 39 (fun h =>
                                                                       qq50) fun h => qq51))))) }
                                                                     have qq53 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq6 qq52 3 qq35 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 4 qq34 63 rfl rfl) _ _ qq36
                                                                     have qq54 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq52 5 qq38 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 6 qq8 63 rfl rfl) _ _
                                                                       (Tropic.spot_intro qq6 qq52 3 qq35 63 rfl rfl) (Tropic.Op.subRow qq6 qq35 qq8)
                                                                     have qq55 := Tropic.Lin.ofZero _ _ true qq34 _ (Tropic.Lin.rzPlus _ _ _ qq53 _ qq54)
                                                                     have qq57 := @Iff.mp _ (Tropic.Good qq6 true true qq38) (Tropic.Op.leSub qq6 qq35 qq8) (And.left (HPrime.log_bounds p))
                                                                     have qq58 := Tropic.Lin.ofGood _ _ _ qq34 _ _ _ (Tropic.spot_intro qq6 qq52 5 qq38 63 rfl rfl) qq57
                                                                     have qq60 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow qq6 2)
                                                                     have qq62 := fun (qq33 : ¬Tropic.Promo qq6 true qq34 qq8) => have qq56 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 6 qq8 63 rfl rfl) qq33 :);
                                                                       have qq59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 6))) qq56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 5))) qq58 :);
                                                                       (Tropic.Lin.finish qq6 qq52 true qq34 true (Tropic.Pack.spot (Nat.pow 63 4)) (@Tropic.spot_intro qq6 _ 4 qq34 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 4)) 1)))
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 5)) (Tropic.Pack.spot (Nat.pow 63 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 3)))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 5)))))
                                                                          (Tropic.Lin.plus _ _ _ _ _ qq55 _ qq59) 0 (@Tropic.checked qq6 qq52 _ 63 rfl rfl) (Tropic.Op.scalePos _ _ _ _ qq60) :)
                                                                     have qq63 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq62)
                                                                     have qq66 := fun (qq64 : Tropic.Good qq6 false false qq34) => Tropic.Op.scalePos _ _ _ _ qq60 (Tropic.Step.of_zero _ _ true qq64)
                                                                     let qq69 := Tropic.Mag.join qq6 (Tropic.Mag.join qq6 qq29 qq43) qq45
                                                                     let qq70 := Scale.v qq10.u
                                                                     let qq71 := Tropic.Mag.join qq6 qq69 qq70
                                                                     have qq77 := @Iff.mp _ (¬Tropic.Cmp qq6 qq26 qq11 qq40) (@Iff.refl _) (@And.right _ _ (@Settings.bounds qq10))
                                                                     have qq78 := Tropic.Step.inv_good qq6 qq11 qq41 rfl false false
                                                                     have qq80 := fun (qq76 : Tropic.Good qq6 false false qq41) => Tropic.Step.cmp_z _ _ _ _ qq77 (Iff.mp qq78 qq76)
                                                                     have qq86 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark qq6 qq71 _ qq45 (@Tropic.Mag.leftMark qq6 qq71 qq69 qq70 (@Tropic.Mag.rootMark qq6 qq71)))
                                                                     have qq87 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq6 qq52 29 _ 63 rfl rfl) qq86
                                                                     have qq90 := @Iff.mp _ (¬Tropic.Cmp qq6 qq70 qq43 qq24) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap qq2)))
                                                                     have qq91 := Tropic.Mag.weak _ _ _ qq20 _ _ (Tropic.spot_intro qq6 qq52 27 qq43 63 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq52 29 _ 63 rfl rfl)
                                                                       (Tropic.Step.cost_lb qq6 qq43) (Tropic.Step.cmp_z _ _ _ _ qq90) (Tropic.Mag.twoMark qq6 qq71)
                                                                     have qq96 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark qq6 qq71)
                                                                     have qq99 := Tropic.Lin.ofZero _ _ true qq24 _ (@Tropic.Lin.rzPlus qq6 qq52 _ (@Tropic.Lin.rscale qq6 qq52 qq34 _ (Tropic.spot_intro qq6 qq52 4 qq34 63 rfl rfl) qq24 _
                                                                       (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) 2 1 qq60) _ (@Tropic.Lin.rzPlus qq6 qq52 _ (@Tropic.Lin.rzTimes qq6 qq52 _ qq53 2) _
                                                                       (@Tropic.Lin.rzTimes qq6 qq52 _ qq54 2)))
                                                                     have qq102 := Tropic.Lin.ofGood _ _ _ qq24 _ _ _ (Tropic.spot_intro qq6 qq52 5 qq38 63 rfl rfl) qq57
                                                                     have qq103 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 5))) qq102 2
                                                                     have qq106 := fun (qq98 : ¬Tropic.Cmp qq6 qq20 qq24 qq8) => have qq100 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq52 6 qq8 63 rfl rfl) qq98 :);
                                                                       have qq101 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 6))) qq100 2 :); have qq104 := (Tropic.Lin.plus _ _ _ _ _ qq99 _
                                                                       (Tropic.Lin.plus _ _ _ _ _ qq101 _ qq103) :); (Tropic.Lin.finish qq6 qq52 true qq24 true (Tropic.Pack.spot (Nat.pow 63 9)) (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl)
                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 4)) 2)
                                                                                                                        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 9)) 1))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                                        (Tropic.Pack.spot (Nat.pow 63 4)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                        (Nat.pow 63 5)) (Tropic.Pack.spot (Nat.pow 63 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 3)))) 2)))
                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 6))) 2) (Tropic.Pack.times
                                                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 5))) 2))) qq104 0 (@Tropic.checked qq6 qq52 _ 63 rfl rfl)
                                                                                                                        (Tropic.Step.pos_one qq6) :)
                                                                     have qq107 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 6 qq8 63 rfl rfl)
                                                                       (Classical.byContradiction qq106) qq27 (Tropic.Mag.twoMark qq6 qq71)
                                                                     have qq110 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq6 qq52 _ (@Tropic.Lin.radd qq6 qq52 qq48 _ (@Tropic.spot_intro qq6 qq52 35 qq48 63 rfl rfl) qq43 _
                                                                       (Tropic.spot_intro qq6 qq52 27 qq43 63 rfl rfl) qq47 _ (@Tropic.spot_intro qq6 qq52 36 qq47 63 rfl rfl) (@Tropic.Op.subRow qq6 qq47 qq43))) 2
                                                                     have qq111 := Tropic.Lin.rzPlus _ _ _ qq110 _ (@Tropic.Lin.rzTimes qq6 qq52 _ (@Tropic.Lin.radd qq6 qq52 qq44 _ (@Tropic.spot_intro qq6 qq52 26 qq44 63 rfl rfl) qq43 _
                                                                       (Tropic.spot_intro qq6 qq52 27 qq43 63 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq52 28 _ 63 rfl rfl) (@Tropic.Op.subRow qq6 _ qq43)) 2)
                                                                     have qq112 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale qq6 qq52 _ _ (@Tropic.spot_intro qq6 qq52 33 _ 63 rfl rfl) qq41 _
                                                                       (Tropic.spot_intro qq6 qq52 10 qq41 63 rfl rfl) 1 1 (@Tropic.Op.scaleMul qq6 qq24 qq41 _ 1 1 (@Tropic.Op.divRow qq6 qq24 qq11) (Tropic.Op.oneRow qq6)))
                                                                     have qq113 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ qq112 2) _ (@Tropic.Lin.rzTimes qq6 qq52 _ (@Tropic.Lin.radd qq6 qq52 _ _
                                                                       (@Tropic.spot_intro qq6 qq52 28 _ 63 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq52 33 _ 63 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq52 34 _ 63 rfl rfl) rfl) 2)
                                                                     have qq114 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq52 _ (@Tropic.Lin.rscale qq6 qq52 qq14 _ (Tropic.spot_intro qq6 qq52 14 qq14 63 rfl rfl) _ _
                                                                       (@Tropic.spot_intro qq6 qq52 34 _ 63 rfl rfl) 1 2 (@Tropic.Op.scaleMul qq6 _ _ qq14 1 2 rfl (Tropic.Op.castRow qq6 2)))) _ (@Tropic.Lin.rzTimes qq6 qq52 _
                                                                       (@Tropic.Lin.radd qq6 qq52 qq49 _ (@Tropic.spot_intro qq6 qq52 37 qq49 63 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq52 38 _ 63 rfl rfl) qq47 _
                                                                       (@Tropic.spot_intro qq6 qq52 36 qq47 63 rfl rfl) (@Tropic.Op.subRow qq6 qq47 _)) 4)
                                                                     have qq115 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq6 qq52 _ (@Tropic.Lin.radd qq6 qq52 qq51 _ (Tropic.spot_intro qq6 qq52 40 qq51 63 rfl rfl) qq50 _
                                                                       (@Tropic.spot_intro qq6 qq52 39 qq50 63 rfl rfl) qq47 _ (@Tropic.spot_intro qq6 qq52 36 qq47 63 rfl rfl) (@Tropic.Op.subRow qq6 qq47 qq50))) 2
                                                                     have qq116 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq6 qq52 _ (@Tropic.Lin.rscale qq6 qq52 qq50 _ (@Tropic.spot_intro qq6 qq52 39 qq50 63 rfl rfl) _ _
                                                                       (@Tropic.spot_intro qq6 qq52 38 _ 63 rfl rfl) 1 2 (@Tropic.Op.scaleMul qq6 _ _ qq50 1 2 rfl (Tropic.Op.castRow qq6 2))) 2) _ qq115
                                                                     have qq117 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq111 _ qq113) _ (Tropic.Lin.rzPlus _ _ _ qq114 _ qq116)
                                                                     have qq120 := @Iff.mp _ (¬Tropic.Cmp qq6 qq26 qq39 qq24) (@Iff.refl _) (@And.left _ _ (@Settings.bounds qq10))
                                                                     have qq122 := fun (qq119 : Tropic.Good qq6 false false qq40) => have qq121 := (@Iff.mp (Tropic.Good qq6 false false qq40) (Tropic.Good qq6 false false qq39)
                                                                       (Tropic.Step.pow_zero_link qq6 qq39 qq40 3 rfl) qq119 :); (Tropic.Step.cmp_z _ _ _ _ qq120 qq121 :)
                                                                     have qq123 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq6 qq52 8 qq11 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 10 qq41 63 rfl rfl) rfl
                                                                       (Tropic.Step.cmp_z _ _ _ _ qq77)
                                                                     let qq124 := Scale.v qq10.r
                                                                     let qq125 := Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 qq26 qq70) qq29) qq124) qq22
                                                                     have qq126 := Tropic.Mag.ofUnit _ _ qq125 _ (Tropic.Mag.negUnit _ _ _ qq123)
                                                                     have qq130 := Tropic.Mag.ofUnit _ _ qq125 _ (@Tropic.Mag.negUnit qq6 qq52 _ (@Tropic.Mag.ofPow qq6 qq52 qq39 _ (@Tropic.spot_intro qq6 qq52 16 qq39 63 rfl rfl) qq40 _
                                                                       (Tropic.spot_intro qq6 qq52 7 qq40 63 rfl rfl) 4 rfl (@Tropic.Step.cmp_z qq6 qq26 qq39 qq24 qq120)))
                                                                     have qq131 := Tropic.Mag.plus _ _ _ _ qq130 _ (@Tropic.Mag.times qq6 qq52 qq125 _ (@Tropic.Mag.strong qq6 qq52 qq125 qq26 qq24 _
                                                                       (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) qq39 _ (@Tropic.spot_intro qq6 qq52 16 qq39 63 rfl rfl) qq120 qq27) 4)
                                                                     have qq133 := Tropic.Lin.ofGood _ _ true qq42 false _ _ (Tropic.spot_intro qq6 qq52 24 qq16 63 rfl rfl) (NF.diff_nonneg qq15 p)
                                                                     have qq139 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq52 _ (@Tropic.Lin.radd qq6 qq52 qq16 _ (Tropic.spot_intro qq6 qq52 24 qq16 63 rfl rfl) qq8 _
                                                                       (Tropic.spot_intro qq6 qq52 6 qq8 63 rfl rfl) qq17 _ (Tropic.spot_intro qq6 qq52 15 qq17 63 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg qq6 qq52 _
                                                                       (@Tropic.Lin.radd qq6 qq52 qq42 _ (Tropic.spot_intro qq6 qq52 25 qq42 63 rfl rfl) qq21 _ (Tropic.spot_intro qq6 qq52 17 qq21 63 rfl rfl) qq16 _
                                                                       (Tropic.spot_intro qq6 qq52 24 qq16 63 rfl rfl) (@Tropic.Op.subRow qq6 qq16 qq21)))
                                                                     have qq141 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl)
                                                                     have qq142 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ qq26 _ qq141) 5
                                                                     have qq145 := Tropic.Mag.ofUnit _ _ qq26 _ (@Tropic.Mag.negUnit qq6 qq52 _ (@Tropic.Mag.ofPow qq6 qq52 qq39 _ (@Tropic.spot_intro qq6 qq52 16 qq39 63 rfl rfl) qq40 _
                                                                       (Tropic.spot_intro qq6 qq52 7 qq40 63 rfl rfl) 4 rfl (@Tropic.Step.cmp_z qq6 qq26 qq39 qq24 qq120)))
                                                                     have qq146 := Tropic.Mag.plus _ _ _ _ qq145 _ (@Tropic.Mag.times qq6 qq52 qq26 _ (@Tropic.Mag.strong qq6 qq52 qq26 qq26 qq24 _
                                                                       (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) qq39 _ (@Tropic.spot_intro qq6 qq52 16 qq39 63 rfl rfl) qq120 qq27) 4)
                                                                     have qq162 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark qq6 qq125 _ qq124 (@Tropic.Mag.leftMark qq6 qq125 _ qq22 (@Tropic.Mag.rootMark qq6 qq125)))
                                                                     have qq168 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark qq6 qq125 _ qq124 (@Tropic.Mag.leftMark qq6 qq125 _ qq22 (@Tropic.Mag.rootMark qq6 qq125)))
                                                                     have qq169 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq6 qq52 19 _ 63 rfl rfl) qq168
                                                                     have qq170 := @Iff.mp _ (¬Tropic.Cmp qq6 qq45 qq29 qq24) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide qq2)))
                                                                     have qq171 := Tropic.Mag.weak _ _ _ qq20 _ _ (Tropic.spot_intro qq6 qq52 18 qq29 63 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq52 19 _ 63 rfl rfl)
                                                                       (Tropic.Step.cost_lb qq6 qq29) (Tropic.Step.cmp_z _ _ _ _ qq170) (Tropic.Mag.twoMark qq6 qq125)
                                                                     have qq172 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq125 _ qq141) _ (Tropic.Mag.plus _ _ _ _ qq169 _ qq171)
                                                                     have qq173 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 18 qq29 63 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                       (@And.left _ _ (@Params.gaps_d qq2))) qq27 _ qq172 (@Tropic.checked qq6 qq52 _ 63 rfl rfl)
                                                                     have qq174 := @Iff.mp _ (¬Tropic.Cmp qq6 qq70 qq10.bar qq24) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps qq10)))
                                                                     have qq175 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq6 qq52 20 _ 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) (@And.right _ _
                                                                       (@Settings.on_r qq10)) (Tropic.Step.cmp_z _ _ _ _ qq174) (@Tropic.Mag.rightMark qq6 qq125 _ qq124 (@Tropic.Mag.leftMark qq6 qq125 _ qq22
                                                                       (@Tropic.Mag.rootMark qq6 qq125)))
                                                                     have qq176 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq52 20 _ 63 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                       (@And.right _ _ (@Params.gaps_d qq2))) qq27 _ qq175 (@Tropic.checked qq6 qq52 _ 63 rfl rfl)
                                                                     have qq178 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq6 qq52 22 _ 63 rfl rfl) (@Tropic.Mag.rightMark qq6 qq125 _ qq22 (@Tropic.Mag.rootMark qq6 qq125))
                                                                     have qq179 := @Iff.mp _ (¬Tropic.Cmp qq6 qq124 qq22 qq24) (@Iff.refl _) (@And.right _ _ (@Settings.on_h qq10))
                                                                     have qq180 := Tropic.Mag.weak _ _ _ qq20 _ _ (Tropic.spot_intro qq6 qq52 21 qq22 63 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq52 22 _ 63 rfl rfl)
                                                                       (Tropic.Step.cost_lb qq6 qq22) (Tropic.Step.cmp_z _ _ _ _ qq179) (Tropic.Mag.twoMark qq6 qq125)
                                                                     have qq181 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq125 _ qq141) _ (Tropic.Mag.plus _ _ _ _ qq178 _ qq180)
                                                                     have qq182 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 21 qq22 63 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                       (@And.right _ _ (@Settings.on_h qq10))) qq27 _ qq181 (@Tropic.checked qq6 qq52 _ 63 rfl rfl)
                                                                     have qq183 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 23 qq23 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) (@And.right _ _
                                                                       (@Settings.on_sharp qq10)) (Tropic.Step.cmp_z _ _ _ _ qq25) (Tropic.Mag.leftMark _ _ _ _ qq162)
                                                                     have qq184 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 23 qq23 63 rfl rfl) qq25 qq27 _ qq183
                                                                       (@Tropic.checked qq6 qq52 _ 63 rfl rfl)
                                                                     have qq200 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 6 qq8 63 rfl rfl)
                                                                       (Classical.byContradiction qq106) qq27 (Tropic.Mag.twoMark qq6 qq125)
                                                                     have qq217 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq6 qq52 _ qq70 qq8 _ (Tropic.spot_intro qq6 qq52 6 qq8 63 rfl rfl) qq24 _
                                                                       (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p qq10 p) hp) (Tropic.Step.cmp_link _ qq20 _ _ qq63 qq66)
                                                                       (@Tropic.Mag.rightMark qq6 _ qq29 qq70 (@Tropic.Mag.rootMark qq6 _))) _ (@Tropic.Mag.weak qq6 qq52 _ qq20 qq34 _ (Tropic.spot_intro qq6 qq52 4 qq34 63 rfl rfl) qq8 _
                                                                       (Tropic.spot_intro qq6 qq52 6 qq8 63 rfl rfl) qq63 qq66 (@Tropic.Mag.twoMark qq6 _))
                                                                     have qq219 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq6 qq52 _ (@Tropic.Lin.radd qq6 qq52 qq44 _ (@Tropic.spot_intro qq6 qq52 26 qq44 63 rfl rfl) qq43 _
                                                                       (Tropic.spot_intro qq6 qq52 27 qq43 63 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq52 28 _ 63 rfl rfl) (@Tropic.Op.subRow qq6 _ qq43)) 2) _ qq113
                                                                     have qq220 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq6 qq52 _ (@Tropic.Lin.radd qq6 qq52 qq46 _ (@Tropic.spot_intro qq6 qq52 32 qq46 63 rfl rfl) qq24 _
                                                                       (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) qq43 _ (Tropic.spot_intro qq6 qq52 27 qq43 63 rfl rfl) (@Tropic.Op.subRow qq6 qq43 qq24)) 2) _
                                                                       (@Tropic.Lin.rzTimes qq6 qq52 _ (@Tropic.Lin.rscale qq6 qq52 qq34 _ (Tropic.spot_intro qq6 qq52 4 qq34 63 rfl rfl) qq24 _
                                                                       (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) 2 1 qq60) 2)
                                                                     have qq221 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq52 _ (@Tropic.Lin.rscale qq6 qq52 qq14 _ (Tropic.spot_intro qq6 qq52 14 qq14 63 rfl rfl) _ _
                                                                       (@Tropic.spot_intro qq6 qq52 34 _ 63 rfl rfl) 1 2 (@Tropic.Op.scaleMul qq6 _ _ qq14 1 2 rfl (Tropic.Op.castRow qq6 2)))) _ qq220
                                                                     have qq222 := Tropic.Lin.ofZero _ _ false qq14 _ (Tropic.Lin.rzPlus _ _ _ qq219 _ qq221)
                                                                     have qq225 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark qq6 qq69 _ qq45 (@Tropic.Mag.rootMark qq6 qq69))
                                                                     have qq226 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq6 qq52 29 _ 63 rfl rfl) qq225
                                                                     have qq232 := Tropic.spot_intro qq6 qq52 28 (Slot.t s) 63 rfl rfl
                                                                     let qq234 := Tropic.Step.zero qq6
                                                                     have qq236 := fun (qq233 : ¬Tropic.Good qq6 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq6 true true (Slot.t s)) (Tropic.Op.ltNot qq6 qq234 (Slot.t s))
                                                                       (Slot.t_pos s) (Tropic.Step.sign_cover _ _ qq233)
                                                                     have qq237 := Tropic.Lin.ofGood _ _ _ qq44 _ _ _ qq232 (Classical.byContradiction qq236)
                                                                     have qq250 := @Iff.mp _ (¬Tropic.Cmp qq6 qq43 qq45 qq24) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap qq2)))
                                                                     have qq251 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq6 qq52 31 _ 63 rfl rfl) (@Tropic.Mag.rightMark qq6 qq69 _ qq45 (@Tropic.Mag.rootMark qq6 qq69))
                                                                     have qq252 := @Iff.mp _ (¬Tropic.Cmp qq6 qq70 qq45 qq24) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide qq2)))
                                                                     have qq253 := Tropic.Mag.weak _ _ _ qq20 _ _ (Tropic.spot_intro qq6 qq52 30 qq45 63 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq52 31 _ 63 rfl rfl)
                                                                       (Tropic.Step.cost_lb qq6 qq45) (Tropic.Step.cmp_z _ _ _ _ qq252) (Tropic.Mag.twoMark qq6 qq69)
                                                                     have qq254 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq69 _ qq141) _ (Tropic.Mag.plus _ _ _ _ qq251 _ qq253)
                                                                     have qq255 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 30 qq45 63 rfl rfl) qq250 qq27 _ qq254
                                                                       (@Tropic.checked qq6 qq52 _ 63 rfl rfl)
                                                                     have qq256 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark qq6 qq69 _ qq45 (@Tropic.Mag.rootMark qq6 qq69))
                                                                     have qq257 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq6 qq52 19 _ 63 rfl rfl) qq256
                                                                     have qq258 := Tropic.Mag.plus _ _ _ _ qq257 _ (@Tropic.Mag.weak qq6 qq52 qq69 qq20 qq29 _ (Tropic.spot_intro qq6 qq52 18 qq29 63 rfl rfl) _ _
                                                                       (@Tropic.spot_intro qq6 qq52 19 _ 63 rfl rfl) (Tropic.Step.cost_lb qq6 qq29) (Tropic.Step.cmp_z _ _ _ _ qq170) (Tropic.Mag.twoMark qq6 qq69))
                                                                     have qq259 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq69 _ qq141) _ qq258
                                                                     have qq260 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 18 qq29 63 rfl rfl) qq170 qq27 _ qq259
                                                                       (@Tropic.checked qq6 qq52 _ 63 rfl rfl)
                                                                     have qq268 := Tropic.Lin.ofZero _ _ true qq46 _ (@Tropic.Lin.rzNeg qq6 qq52 _ (@Tropic.Lin.radd qq6 qq52 qq46 _ (Tropic.spot_intro qq6 qq52 32 qq46 63 rfl rfl) qq24 _
                                                                       (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) qq43 _ (Tropic.spot_intro qq6 qq52 27 qq43 63 rfl rfl) (@Tropic.Op.subRow qq6 qq43 qq24)))
                                                                     have qq271 := fun (qq269 : ¬Tropic.Good qq6 true false qq24) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ qq269)
                                                                     have qq272 := Tropic.Lin.ofGood _ _ _ qq46 _ _ _ (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) (Classical.byContradiction qq271)
                                                                     have qq277 := fun (qq275 : Tropic.Good qq6 true true qq46) => @Iff.mp (1 < qq43) _ (Tropic.Op.ltNot qq6 qq24 qq43) (@And.left _ _ (@Params.gaps_slotCap qq2)) (@Iff.mpr _ _
                                                                       (@Tropic.Op.leSub qq6 qq43 qq24) qq275)
                                                                     have qq279 := fun (qq267 : ¬Tropic.Promo qq6 true qq46 qq43) => have qq273 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 27 qq43 63 rfl rfl) qq267 :);
                                                                       have qq274 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 9)) qq272 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 27))) qq273 :);
                                                                       (Tropic.Lin.finish qq6 qq52 true qq46 true (Tropic.Pack.spot (Nat.pow 63 32)) (Tropic.spot_intro qq6 qq52 32 qq46 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 32)) (Tropic.Pack.spot (Nat.pow 63 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 27)))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 27))))) (Tropic.Lin.plus _ _ _ _ _ qq268 _ qq274) 0
                                                                          (@Tropic.checked qq6 qq52 _ 63 rfl rfl) qq277 :)
                                                                     have qq280 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq279)
                                                                     have qq284 := fun (qq281 : Tropic.Good qq6 false false qq46) => have qq282 := (@Iff.mpr _ (Tropic.Good qq6 true true qq46) (Tropic.Op.leSub qq6 qq43 qq24)
                                                                       (Tropic.Step.of_zero _ _ true qq281) :); (@Iff.mp (1 < qq43) _ (Tropic.Op.ltNot qq6 qq24 qq43) (And.left (Params.gaps_slotCap qq2)) qq282 :)
                                                                     have qq285 := Tropic.Mag.weak _ _ _ qq20 _ _ (Tropic.spot_intro qq6 qq52 32 qq46 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 27 qq43 63 rfl rfl) qq280 qq284
                                                                       (Tropic.Mag.twoMark qq6 qq69)
                                                                     let qq299 := Tropic.Mag.join qq6 qq29 qq70
                                                                     have qq305 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark qq6 qq299)
                                                                     have qq306 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq6 qq52 19 _ 63 rfl rfl) qq305
                                                                     have qq307 := Tropic.Mag.plus _ _ _ _ qq306 _ (@Tropic.Mag.weak qq6 qq52 qq299 qq20 qq29 _ (Tropic.spot_intro qq6 qq52 18 qq29 63 rfl rfl) _ _
                                                                       (@Tropic.spot_intro qq6 qq52 19 _ 63 rfl rfl) (Tropic.Step.cost_lb qq6 qq29) (Tropic.Step.cmp_z _ _ _ _ qq170) (Tropic.Mag.twoMark qq6 qq299))
                                                                     have qq308 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq299 _ qq141) _ qq307
                                                                     have qq309 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 18 qq29 63 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                       (@And.left _ _ (@Params.gaps_d qq2))) qq27 _ qq308 (@Tropic.checked qq6 qq52 _ 63 rfl rfl)
                                                                     have qq318 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq52 35 qq48 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 27 qq43 63 rfl rfl) _ _
                                                                       (Tropic.spot_intro qq6 qq52 36 qq47 63 rfl rfl) (Tropic.Op.subRow qq6 qq47 qq43)
                                                                     have qq319 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq6 qq52 _ (@Tropic.Lin.radd qq6 qq52 qq49 _ (@Tropic.spot_intro qq6 qq52 37 qq49 63 rfl rfl) _ _
                                                                       (@Tropic.spot_intro qq6 qq52 38 _ 63 rfl rfl) qq47 _ (Tropic.spot_intro qq6 qq52 36 qq47 63 rfl rfl) (@Tropic.Op.subRow qq6 qq47 _))) 2
                                                                     have qq320 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq52 40 qq51 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 39 qq50 63 rfl rfl) _ _
                                                                       (Tropic.spot_intro qq6 qq52 36 qq47 63 rfl rfl) (Tropic.Op.subRow qq6 qq47 qq50)
                                                                     have qq321 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq52 _ (@Tropic.Lin.rscale qq6 qq52 qq50 _ (@Tropic.spot_intro qq6 qq52 39 qq50 63 rfl rfl) _ _
                                                                       (@Tropic.spot_intro qq6 qq52 38 _ 63 rfl rfl) 1 2 (@Tropic.Op.scaleMul qq6 _ _ qq50 1 2 rfl (Tropic.Op.castRow qq6 2)))) _ qq320
                                                                     have qq322 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq318 _ qq319) _ qq321
                                                                     have qq327 := fun (qq325 : ¬Tropic.Good qq6 true false qq49) => Iff.mp (Tropic.Op.ltNot qq6 (HB.a (Slot.I s)) qq47) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                                                       (@Tropic.Op.leSub qq6 qq47 _) (@Tropic.Step.sign_cover qq6 qq49 qq325))
                                                                     have qq328 := Tropic.Lin.ofGood _ _ _ qq48 _ _ _ (Tropic.spot_intro qq6 qq52 37 qq49 63 rfl rfl) (Classical.byContradiction qq327)
                                                                     have qq329 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 37)) qq328 2
                                                                     have qq330 := @Iff.mp _ (Tropic.Good qq6 true true qq51) (Tropic.Op.leSub qq6 qq47 qq50) (Params.b_le s)
                                                                     have qq331 := Tropic.Lin.ofGood _ _ _ qq48 _ _ _ (Tropic.spot_intro qq6 qq52 40 qq51 63 rfl rfl) qq330
                                                                     have qq332 := Tropic.Lin.plus _ _ _ _ _ qq329 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 40))) qq331
                                                                     have qq342 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq6 qq52 31 _ 63 rfl rfl) (@Tropic.Mag.rightMark qq6 qq71 _ qq45 (@Tropic.Mag.leftMark qq6 qq71 qq69 qq70
                                                                       (Tropic.Mag.rootMark qq6 qq71)))
                                                                     have qq343 := Tropic.Mag.plus _ _ _ _ qq342 _ (@Tropic.Mag.weak qq6 qq52 qq71 qq20 qq45 _ (Tropic.spot_intro qq6 qq52 30 qq45 63 rfl rfl) _ _
                                                                       (@Tropic.spot_intro qq6 qq52 31 _ 63 rfl rfl) (Tropic.Step.cost_lb qq6 qq45) (Tropic.Step.cmp_z _ _ _ _ qq252) (Tropic.Mag.twoMark qq6 qq71))
                                                                     have qq344 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq71 _ qq141) _ qq343
                                                                     have qq345 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 30 qq45 63 rfl rfl) qq250 qq27 _ qq344
                                                                       (@Tropic.checked qq6 qq52 _ 63 rfl rfl)
                                                                     have qq346 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark qq6 qq71 _ qq45 (@Tropic.Mag.leftMark qq6 qq71 qq69 qq70 (Tropic.Mag.rootMark qq6 qq71)))
                                                                     have qq347 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq6 qq52 19 _ 63 rfl rfl) qq346
                                                                     have qq348 := Tropic.Mag.plus _ _ _ _ qq347 _ (@Tropic.Mag.weak qq6 qq52 qq71 qq20 qq29 _ (Tropic.spot_intro qq6 qq52 18 qq29 63 rfl rfl) _ _
                                                                       (@Tropic.spot_intro qq6 qq52 19 _ 63 rfl rfl) (Tropic.Step.cost_lb qq6 qq29) (Tropic.Step.cmp_z _ _ _ _ qq170) (Tropic.Mag.twoMark qq6 qq71))
                                                                     have qq349 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq71 _ qq141) _ qq348
                                                                     have qq350 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 18 qq29 63 rfl rfl) qq170 qq27 _ qq349
                                                                       (@Tropic.checked qq6 qq52 _ 63 rfl rfl)
                                                                     have qq352 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 18 qq29 63 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                       (@And.left _ _ (@Params.gaps_d qq2))) qq27 _ qq349 (@Tropic.checked qq6 qq52 _ 63 rfl rfl)
                                                                     have qq402 := @Iff.mp _ (Tropic.Good qq6 true true qq48) (Tropic.Op.leSub qq6 qq47 qq43) (@And.left _ _ hs)
                                                                     have qq403 := Tropic.Lin.ofGood _ _ _ qq49 _ _ _ (Tropic.spot_intro qq6 qq52 35 qq48 63 rfl rfl) qq402
                                                                     have qq404 := Tropic.Lin.ofGood _ _ _ qq49 _ _ _ (Tropic.spot_intro qq6 qq52 40 qq51 63 rfl rfl) qq330
                                                                     have qq405 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 35))) qq403 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 40))) qq404
                                                                     have qq410 := fun (qq408 : Tropic.Good qq6 true true qq49) => Iff.mp (Tropic.Op.ltNot qq6 (HB.a (Slot.I s)) qq47) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                                                       (@Tropic.Op.leSub qq6 qq47 _) qq408)
                                                                     have qq412 := fun (qq401 : ¬Tropic.Cmp qq6 qq20 qq49 qq43) => have qq406 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                       (Tropic.spot_intro qq6 qq52 27 qq43 63 rfl rfl) qq401 :); have qq407 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq6 qq52 _ qq49 _ qq322) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 63 27))) qq406 :); (Tropic.Lin.finish qq6 qq52 true qq49 true (Tropic.Pack.spot (Nat.pow 63 37))
                                                                                                                        (Tropic.spot_intro qq6 qq52 37 qq49 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 35)) (Tropic.Pack.spot (Nat.pow 63 27)))
                                                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 36)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 37)) (Tropic.Pack.spot (Nat.pow 63 38))) (Tropic.Pack.swap
                                                                                                                        (Tropic.Pack.spot (Nat.pow 63 36))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                                        (Tropic.Pack.spot (Nat.pow 63 39)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 38)) 2))))
                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 40)) (Tropic.Pack.spot (Nat.pow 63 39)))
                                                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 36)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 27))))
                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 35))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                        (Nat.pow 63 40))))) (Tropic.Lin.plus _ _ _ _ _ qq407 _ qq405) 1 (@Tropic.checked qq6 qq52 _ 63 rfl rfl) qq410 :)
                                                                     have qq416 := fun (qq413 : Tropic.Good qq6 false false qq49) => have qq414 := (@Iff.mpr _ (Tropic.Good qq6 true true qq49) (Tropic.Op.leSub qq6 qq47 (HB.a (Slot.I s)))
                                                                       (Tropic.Step.of_zero _ _ true qq413) :); (Iff.mp (Tropic.Op.ltNot qq6 (HB.a (Slot.I s)) qq47) (HB.lt (Slot.I s)) qq414 :)
                                                                     have qq417 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 37 qq49 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 27 qq43 63 rfl rfl)
                                                                       (Classical.byContradiction qq412) qq416 (Tropic.Mag.twoMark qq6 qq71)
                                                                     have qq433 := Tropic.Lin.ofGood _ _ _ qq51 _ _ _ (Tropic.spot_intro qq6 qq52 35 qq48 63 rfl rfl) qq402
                                                                     have qq434 := Tropic.Lin.ofGood _ _ _ qq51 _ _ _ (Tropic.spot_intro qq6 qq52 37 qq49 63 rfl rfl) (Classical.byContradiction qq327)
                                                                     have qq435 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 37)) qq434 2
                                                                     have qq436 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 35))) qq433 _ qq435
                                                                     have qq448 := Tropic.checked qq6 qq52 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 9))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 9)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 63 11)) (Tropic.Pack.spot (Nat.pow 63 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 63 11)) (Tropic.Pack.spot (Nat.pow 63 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 13))))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 13)) (Tropic.Pack.spot (Nat.pow 63 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2)))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 14)) (Tropic.Pack.spot (Nat.pow 63 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 63 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 29)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 29))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 27)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 9)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 63 17)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 17))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 40)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 63 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 40))))))))) 63 rfl rfl
                                                                     have qq462 := Tropic.checked qq6 qq52 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 63 24)) (Tropic.Pack.spot (Nat.pow 63 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 15))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 25)) (Tropic.Pack.spot (Nat.pow 63 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 24)))))) (Tropic.Pack.spot
                                                                       (Nat.pow 63 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 17)) (Tropic.Pack.spot (Nat.pow 63 25)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                       (Nat.pow 63 15)) 1))) 63 rfl rfl
                                                                     have qq474 := Tropic.checked qq6 qq52 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 17))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 15)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 63 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 25)))))) 63 rfl rfl
                                                                     have qq478 := @Iff.mp (Params.fare qq2 p qq3 ≤ qq18) (Tropic.Good qq6 true true qq37) (Tropic.Op.leSub qq6 qq12 qq18) (@And.right _ _ (@Params.sepBill_le qq2 s p))
                                                                     have qq479 := Tropic.Lin.ofGood _ _ _ qq12 _ _ _ (Tropic.spot_intro qq6 qq52 0 qq37 63 rfl rfl) qq478
                                                                     have qq481 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq52 0 qq37 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 1 qq18 63 rfl rfl) _ _
                                                                       (Tropic.spot_intro qq6 qq52 2 qq12 63 rfl rfl) (Tropic.Op.subRow qq6 qq12 qq18)
                                                                     have qq486 := fun (qq484 : ¬Tropic.Good qq6 true false qq8) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq62) (Tropic.Step.sign_cover _ _ qq484)
                                                                     have qq487 := Tropic.Step.prod_sign qq6 qq7 qq8 qq9 rfl false false (@And.left _ _ (@Params.sepBill_le qq2 s p)) (Classical.byContradiction qq486)
                                                                     have qq490 := fun (qq488 : ¬Tropic.Good qq6 true false qq41) => @Iff.mp (qq11 > 0) (¬Tropic.Good qq6 true true qq11) (Tropic.Op.ltNot qq6 qq234 qq11) (@And.left _ _
                                                                       (@Settings.on_n qq10)) (@Iff.mp _ _ (@Tropic.Step.inv_good qq6 qq11 qq41 rfl _ _) (@Tropic.Step.sign_cover qq6 qq41 qq488))
                                                                     have qq491 := Tropic.Step.prod_sign qq6 qq9 qq41 qq12 (Tropic.Op.divRow qq6 qq9 qq11) false false qq487 (Classical.byContradiction qq490)
                                                                     have qq495 := fun (qq1 : ¬Scale.Mod (Params.d qq2) (Params.load qq2 qq3)) => have qq32 := (fun (qq28 : Tropic.Good qq6 false false qq7) =>
                                                                       Tropic.Step.cmp_z qq6 qq29 qq30 qq24 qq1 (@Tropic.Step.prod_left qq6 qq7 _ _ (@Tropic.Op.divRow qq6 qq7 qq11) qq28) :);
                                                                       have qq67 := (Tropic.Step.prod_nz qq6 qq7 qq8 qq9 rfl qq32 (Tropic.Step.cmp_link _ qq20 _ _ qq63 qq66) :); have qq68 := (Tropic.Mag.ofMul _ _ _ _
                                                                       (Tropic.spot_intro qq6 qq52 11 qq7 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 6 qq8 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 13 qq9 63 rfl rfl) (@Eq.refl (NSA.Obj.El
                                                                       (fixed ℝ)) qq9) qq67 :); have qq72 := (Tropic.Mag.ofUnit _ _ qq71 _ (Tropic.Mag.negUnit _ _ _ qq68) :); have qq73 := (Tropic.Mag.ofMul _ _ _ _
                                                                       (Tropic.spot_intro qq6 qq52 11 qq7 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 10 qq41 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 12 qq30 63 rfl rfl)
                                                                       (Tropic.Op.divRow qq6 qq7 qq11) (Tropic.Step.cmp_z qq6 qq29 qq30 qq24 qq1) :); have qq74 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq71 _ qq73) _ qq72 :);
                                                                       have qq75 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 _ _ _ (@Tropic.Mag.ofOne qq6 _ _ (@Tropic.spot_intro qq6 _ 9 qq24 63 rfl rfl))) _ qq74 :);
                                                                       have qq81 := (Tropic.Step.prod_nz _ qq9 _ qq12 (Tropic.Op.divRow qq6 qq9 qq11) qq67 qq80 :); have qq82 := (Tropic.Mag.ofMul _ _ _ _
                                                                       (Tropic.spot_intro qq6 qq52 13 qq9 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 10 qq41 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 2 qq12 63 rfl rfl)
                                                                       (Tropic.Op.divRow qq6 qq9 qq11) qq81 :); have qq83 := (Tropic.Mag.ofUnit _ _ qq71 _ (Tropic.Mag.negUnit _ _ _ qq82) :); have qq127 := (Tropic.Mag.plus _ _ _ _ qq126 _
                                                                       (@Tropic.Mag.ofUnit qq6 qq52 qq125 _ qq73) :); have qq128 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq6 qq52 _ _ (@Tropic.Mag.ofUnit qq6 qq52 _ _
                                                                       (@Tropic.Mag.ofOne qq6 qq52 _ (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl))) 5) _ qq127 :); have qq143 := (Tropic.Mag.plus _ _ _ _ qq142 _
                                                                       (@Tropic.Mag.plus qq6 qq52 qq26 _ (@Tropic.Mag.ofUnit qq6 qq52 qq26 _ (Tropic.Mag.negUnit _ _ _ qq123)) _ (@Tropic.Mag.ofUnit qq6 qq52 qq26 _ qq73)) :);
                                                                       have qq144 := (Tropic.Mag.plus _ _ _ _ qq143 _ (@Tropic.Mag.plus qq6 qq52 qq26 _ (@Tropic.Mag.strong qq6 qq52 qq26 qq29 qq24 _
                                                                       (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) qq30 _ (Tropic.spot_intro qq6 qq52 12 qq30 63 rfl rfl) qq1 qq27) _ (@Tropic.Mag.plus qq6 qq52 qq26 _
                                                                       (@Tropic.Mag.ofUnit qq6 qq52 qq26 _ (Tropic.Mag.negUnit _ _ _ qq68)) _ (@Tropic.Mag.ofUnit qq6 qq52 qq26 _ (Tropic.Mag.negUnit _ _ _ qq82)))) :); have qq476 := (fun
                                                                       (qq4 : Tropic.Promo qq6 true qq12 qq18) => have qq84 := (Tropic.Step.cmp_link _ qq20 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq4) qq81 :);
                                                                       have qq85 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq6 qq52 14 qq14 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 15 qq17 63 rfl rfl) _ _
                                                                       (Tropic.spot_intro qq6 qq52 1 qq18 63 rfl rfl) rfl qq84 :); have qq88 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq71 _ qq85) _ qq87 :);
                                                                       have qq89 := (Tropic.Mag.plus _ _ _ _ qq75 _ (Tropic.Mag.plus _ _ _ _ qq83 _ qq88) :); have qq95 := (fun (qq92 : Tropic.Good qq6 false false qq17) =>
                                                                       have qq93 := (Tropic.Step.prod_right qq6 qq14 qq17 qq18 rfl qq92 :); (Tropic.Step.cmp_link _ qq20 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq4) qq81 qq93 :) :);
                                                                       have qq129 := (Tropic.Mag.plus _ _ _ _ qq128 _ (@Tropic.Mag.plus qq6 qq52 qq125 _ (@Tropic.Mag.plus qq6 qq52 qq125 _ (@Tropic.Mag.strong qq6 qq52 qq125 qq29 qq24 _
                                                                       (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) qq30 _ (Tropic.spot_intro qq6 qq52 12 qq30 63 rfl rfl) qq1 qq27) _ (@Tropic.Mag.ofUnit qq6 qq52 qq125 _
                                                                       (Tropic.Mag.negUnit _ _ _ qq68))) _ (@Tropic.Mag.plus qq6 qq52 qq125 _ (@Tropic.Mag.ofUnit qq6 qq52 qq125 _ (Tropic.Mag.negUnit _ _ _ qq82)) _
                                                                       (@Tropic.Mag.ofUnit qq6 qq52 qq125 _ qq85))) :); have qq147 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 qq52 qq26 _ qq85) _ qq146 :);
                                                                       have qq148 := (Tropic.Mag.weak _ _ _ qq20 _ _ (Tropic.spot_intro qq6 qq52 2 qq12 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 1 qq18 63 rfl rfl)
                                                                       (Tropic.Step.promo_cmp _ _ _ _ qq4) qq81 (Tropic.Mag.twoMark qq6 qq26) :); have qq152 := (fun (qq149 : Tropic.Good qq6 false false qq14) =>
                                                                       have qq150 := (Tropic.Step.prod_left qq6 qq14 qq17 qq18 rfl qq149 :); (Tropic.Step.cmp_link _ qq20 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq4) qq81 qq150 :) :);
                                                                       have qq206 := (fun (qq118 : Tropic.Cmp qq6 qq20 qq14 qq41) => have qq153 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 14 qq14 63 rfl rfl) _ _
                                                                       (Tropic.spot_intro qq6 qq52 10 qq41 63 rfl rfl) qq118 qq152 (Tropic.Mag.twoMark qq6 qq26) :); have qq158 := (fun (qq140 : Tropic.Cmp qq6 qq20 qq17 qq8) =>
                                                                       have qq154 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 15 qq17 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 6 qq8 63 rfl rfl) qq140 qq95
                                                                       (Tropic.Mag.twoMark qq6 qq26) :); have qq155 := (Tropic.Mag.plus _ _ _ _ qq148 _ (Tropic.Mag.plus _ _ _ _ qq153 _ qq154) :);
                                                                       have qq156 := (Tropic.Mag.plus _ _ _ _ qq144 _ (Tropic.Mag.plus _ _ _ _ qq147 _ qq155) :); have qq157 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                       (Tropic.spot_intro qq6 qq52 7 qq40 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 8 qq11 63 rfl rfl) qq77 qq122 _ qq156 (@Tropic.checked qq6 qq52 _ 63 rfl rfl) :);
                                                                       (Tropic.Mag.finish _ _ qq157 :) :); have qq159 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq6 qq52 6 qq8 63 rfl rfl) qq158 :);
                                                                       have qq160 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq17 _ qq139) (Tropic.Pack.spot (Nat.pow 63 6)) qq159 :); have qq186 := (fun
                                                                       (qq161 : Tropic.Cmp qq6 qq20 qq17 qq21) => have qq163 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 17 qq21 63 rfl rfl) _ _
                                                                       (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) (Params.mod_rd qq2) (Tropic.Step.cmp_link _ _ _ _ qq161 qq95) (Tropic.Mag.rightMark _ _ _ _ qq162) :);
                                                                       have qq164 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq6 qq52 qq125 _ (@Tropic.Mag.strong qq6 qq52 qq125 qq26 qq24 _
                                                                       (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) qq39 _ (@Tropic.spot_intro qq6 qq52 16 qq39 63 rfl rfl) qq120 qq27) 4) _ qq163 :); have qq165 := (Tropic.Mag.plus _ _ _ _
                                                                       (@Tropic.Mag.plus qq6 qq52 qq125 _ (@Tropic.Mag.weak qq6 qq52 qq125 qq20 qq24 _ (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) qq8 _
                                                                       (Tropic.spot_intro qq6 qq52 6 qq8 63 rfl rfl) (Classical.byContradiction qq106) qq27 (@Tropic.Mag.twoMark qq6 qq125)) _ (@Tropic.Mag.weak qq6 qq52 qq125 qq20 qq12 _
                                                                       (Tropic.spot_intro qq6 qq52 2 qq12 63 rfl rfl) qq18 _ (Tropic.spot_intro qq6 qq52 1 qq18 63 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq4) qq81
                                                                       (@Tropic.Mag.twoMark qq6 qq125))) _ (@Tropic.Mag.plus qq6 qq52 qq125 _ (@Tropic.Mag.weak qq6 qq52 qq125 qq20 qq14 _
                                                                       (Tropic.spot_intro qq6 qq52 14 qq14 63 rfl rfl) qq41 _ (Tropic.spot_intro qq6 qq52 10 qq41 63 rfl rfl) qq118 qq152 (@Tropic.Mag.twoMark qq6 qq125)) _
                                                                       (@Tropic.Mag.weak qq6 qq52 qq125 qq20 qq17 _ (Tropic.spot_intro qq6 qq52 15 qq17 63 rfl rfl) qq21 _ (Tropic.spot_intro qq6 qq52 17 qq21 63 rfl rfl) qq161 qq95
                                                                       (@Tropic.Mag.twoMark qq6 qq125))) :); have qq166 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq130 _ qq164) _ qq165 :);
                                                                       have qq167 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 7 qq40 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 8 qq11 63 rfl rfl) qq77 qq122 _
                                                                       (Tropic.Mag.plus _ _ _ _ qq129 _ qq166) (@Tropic.checked qq6 qq52 _ 63 rfl rfl) :); have qq177 := (Tropic.Mag.joinOut _ _ _ _
                                                                       (Tropic.Mag.joinOut _ _ _ _ qq167 qq173) qq176 :); have qq185 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq177 qq182) qq184 :);
                                                                       (Tropic.Mag.finish _ _ qq185 :) :); have qq187 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq6 qq52 17 qq21 63 rfl rfl) qq186 :); have qq191 := (fun
                                                                       (qq138 : ¬Tropic.Cmp qq6 qq20 qq17 qq42) => have qq188 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq6 qq52 25 qq42 63 rfl rfl) qq138 :);
                                                                       have qq189 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 17)) qq187 (Tropic.Pack.spot (Nat.pow 63 25)) qq188 :); (Tropic.Lin.finish qq6 qq52 false qq17 false
                                                                       (Tropic.Pack.spot (Nat.pow 63 15)) (Tropic.spot_intro qq6 qq52 15 qq17 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 24)) (Tropic.Pack.spot (Nat.pow 63 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 15)))))
                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 25)) (Tropic.Pack.spot (Nat.pow 63 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 63 24)))))) (Tropic.Pack.spot (Nat.pow 63 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 17)) (Tropic.Pack.spot (Nat.pow 63 25))))
                                                                       (Tropic.Lin.plus _ _ _ _ _ qq160 _ qq189) 0 (@Tropic.checked qq6 qq52 _ 63 rfl rfl) qq95 :) :); have qq194 := (fun (qq137 : Tropic.Good qq6 true false qq42) =>
                                                                       have qq192 := (Tropic.Step.sign_zero _ _ qq137 (@Iff.mp _ _ (@Tropic.Op.leSub qq6 qq16 qq21) (@Params.diff_le qq2 p)) :); (Tropic.Step.cmp_link _ _ _ _
                                                                       (Classical.byContradiction qq191) qq95 qq192 :) :); have qq196 := (fun (qq132 : ¬Tropic.Cmp qq6 qq20 qq42 qq21) => have qq134 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                       (Tropic.spot_intro qq6 qq52 17 qq21 63 rfl rfl) qq132 :); have qq135 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 24)) qq133 (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 63 17))) qq134 :); have qq136 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq6 qq52 _ qq42 _ (@Tropic.Lin.radd qq6 qq52 qq42 _
                                                                       (Tropic.spot_intro qq6 qq52 25 qq42 63 rfl rfl) qq21 _ (Tropic.spot_intro qq6 qq52 17 qq21 63 rfl rfl) qq16 _ (@Tropic.spot_intro qq6 qq52 24 qq16 63 rfl rfl)
                                                                       (@Tropic.Op.subRow qq6 qq16 qq21))) _ qq135 :); (Tropic.Lin.finish qq6 qq52 true qq42 false (Tropic.Pack.spot (Nat.pow 63 25))
                                                                       (Tropic.spot_intro qq6 qq52 25 qq42 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 25)) (Tropic.Pack.spot
                                                                       (Nat.pow 63 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 24)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 24)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 63 17))))) qq136 0 (@Tropic.checked qq6 qq52 _ 63 rfl rfl) qq194 :) :); have qq197 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq191) qq95 :);
                                                                       have qq198 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq196) qq197 :); have qq199 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                       (Tropic.spot_intro qq6 qq52 17 qq21 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) (Params.mod_rd qq2) qq198 (Tropic.Mag.rightMark _ _ _ _ qq162) :);
                                                                       have qq201 := (Tropic.Mag.plus _ _ _ _ qq131 _ (Tropic.Mag.plus _ _ _ _ qq199 _ qq200) :); have qq202 := (Tropic.Mag.plus _ _ _ _ qq201 _
                                                                       (@Tropic.Mag.plus qq6 qq52 qq125 _ (@Tropic.Mag.plus qq6 qq52 qq125 _ (@Tropic.Mag.weak qq6 qq52 qq125 qq20 qq12 _ (Tropic.spot_intro qq6 qq52 2 qq12 63 rfl rfl) qq18 _
                                                                       (Tropic.spot_intro qq6 qq52 1 qq18 63 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq4) qq81 (Tropic.Mag.twoMark qq6 qq125)) _ (@Tropic.Mag.weak qq6 qq52 qq125 qq20 qq14 _
                                                                       (Tropic.spot_intro qq6 qq52 14 qq14 63 rfl rfl) qq41 _ (Tropic.spot_intro qq6 qq52 10 qq41 63 rfl rfl) qq118 qq152 (Tropic.Mag.twoMark qq6 qq125))) _
                                                                       (@Tropic.Mag.plus qq6 qq52 qq125 _ (@Tropic.Mag.weak qq6 qq52 qq125 qq20 qq17 _ (Tropic.spot_intro qq6 qq52 15 qq17 63 rfl rfl) qq42 _
                                                                       (Tropic.spot_intro qq6 qq52 25 qq42 63 rfl rfl) (Classical.byContradiction qq191) qq95 (Tropic.Mag.twoMark qq6 qq125)) _ (@Tropic.Mag.weak qq6 qq52 qq125 qq20 qq42 _
                                                                       (Tropic.spot_intro qq6 qq52 25 qq42 63 rfl rfl) qq21 _ (Tropic.spot_intro qq6 qq52 17 qq21 63 rfl rfl) (Classical.byContradiction qq196) qq197
                                                                       (Tropic.Mag.twoMark qq6 qq125)))) :); have qq203 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 7 qq40 63 rfl rfl) _ _
                                                                       (Tropic.spot_intro qq6 qq52 8 qq11 63 rfl rfl) qq77 qq122 _ (Tropic.Mag.plus _ _ _ _ qq129 _ qq202) (@Tropic.checked qq6 qq52 _ 63 rfl rfl) :);
                                                                       have qq204 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq203 qq173) qq176 :); have qq205 := (Tropic.Mag.joinOut _ _ _ _
                                                                       (Tropic.Mag.joinOut _ _ _ _ qq204 qq182) qq184 :); (Tropic.Mag.finish _ _ qq205 :) :); have qq207 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                       (Tropic.spot_intro qq6 qq52 10 qq41 63 rfl rfl) qq206 :); have qq208 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 10))) qq207 2 :);
                                                                       have qq224 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq6 qq52 qq69 _ (@Tropic.Mag.ofUnit qq6 qq52 qq69 _ qq141) _ (@Tropic.Mag.ofUnit qq6 qq52 qq69 _ qq73)) _
                                                                       (@Tropic.Mag.plus qq6 qq52 qq69 _ (@Tropic.Mag.ofUnit qq6 qq52 qq69 _ (Tropic.Mag.negUnit _ _ _ qq68)) _ (@Tropic.Mag.plus qq6 qq52 qq69 _
                                                                       (@Tropic.Mag.ofUnit qq6 qq52 qq69 _ (Tropic.Mag.negUnit _ _ _ qq82)) _ (@Tropic.Mag.ofUnit qq6 qq52 qq69 _ qq85))) :); have qq227 := (Tropic.Mag.plus _ _ _ _ qq226 _
                                                                       (@Tropic.Mag.plus qq6 qq52 qq69 _ (@Tropic.Mag.weak qq6 qq52 qq69 qq20 qq43 _ (Tropic.spot_intro qq6 qq52 27 qq43 63 rfl rfl) _ _
                                                                       (@Tropic.spot_intro qq6 qq52 29 _ 63 rfl rfl) (Tropic.Step.cost_lb qq6 qq43) (Tropic.Step.cmp_z _ _ _ _ qq90) (@Tropic.Mag.twoMark qq6 qq69)) _
                                                                       (@Tropic.Mag.weak qq6 qq52 qq69 qq20 qq12 _ (Tropic.spot_intro qq6 qq52 2 qq12 63 rfl rfl) qq18 _ (Tropic.spot_intro qq6 qq52 1 qq18 63 rfl rfl)
                                                                       (Tropic.Step.promo_cmp _ _ _ _ qq4) qq81 (@Tropic.Mag.twoMark qq6 qq69))) :); have qq311 := (fun (qq216 : Tropic.Cmp qq6 qq20 qq17 qq8) =>
                                                                       have qq229 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 15 qq17 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 6 qq8 63 rfl rfl) qq216 qq95
                                                                       (Tropic.Mag.twoMark qq6 qq69) :); have qq262 := (fun (qq223 : Tropic.Cmp qq6 qq20 qq14 qq44) => have qq228 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                       (Tropic.spot_intro qq6 qq52 14 qq14 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 26 qq44 63 rfl rfl) qq223 qq152 (Tropic.Mag.twoMark qq6 qq69) :); have qq242 := (fun
                                                                       (qq240 : Tropic.Good qq6 true false qq44) => have qq241 := (Tropic.Step.sign_zero _ _ qq240 (@Iff.mp _ _ (@Tropic.Op.leSub qq6 _ qq43) (@And.right _ _
                                                                       (@And.right _ _ hs))) :); (Tropic.Step.cmp_link _ _ _ _ qq223 qq152 qq241 :) :); have qq244 := (fun (qq230 : ¬Tropic.Promo qq6 true qq44 qq43) =>
                                                                       have qq231 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 27 qq43 63 rfl rfl) qq230 :); have qq238 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 63 27))) qq231 (Tropic.Pack.spot (Nat.pow 63 28)) qq237 :); have qq239 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq6 qq52 _ qq44 _
                                                                       (@Tropic.Lin.radd qq6 qq52 qq44 _ (Tropic.spot_intro qq6 qq52 26 qq44 63 rfl rfl) qq43 _ (Tropic.spot_intro qq6 qq52 27 qq43 63 rfl rfl) _ _
                                                                       (@Tropic.spot_intro qq6 qq52 28 _ 63 rfl rfl) (@Tropic.Op.subRow qq6 _ qq43))) _ qq238 :); (Tropic.Lin.finish qq6 qq52 true qq44 false (Tropic.Pack.spot (Nat.pow 63 26))
                                                                       (Tropic.spot_intro qq6 qq52 26 qq44 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 26)) (Tropic.Pack.spot
                                                                       (Nat.pow 63 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 28)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 27))) (Tropic.Pack.spot
                                                                       (Nat.pow 63 28)))) qq239 0 (@Tropic.checked qq6 qq52 _ 63 rfl rfl) qq242 :) :); have qq245 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq244) :);
                                                                       have qq246 := (Tropic.Mag.weak _ _ _ qq20 _ _ (Tropic.spot_intro qq6 qq52 26 qq44 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 27 qq43 63 rfl rfl) qq245
                                                                       (Tropic.Step.cmp_link _ _ _ _ qq223 qq152) (Tropic.Mag.twoMark qq6 qq69) :); have qq247 := (Tropic.Mag.plus _ _ _ _ qq228 _ (Tropic.Mag.plus _ _ _ _ qq229 _ qq246) :);
                                                                       have qq248 := (Tropic.Mag.plus _ _ _ _ qq224 _ (Tropic.Mag.plus _ _ _ _ qq227 _ qq247) :); have qq249 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                       (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 12 qq30 63 rfl rfl) qq1 qq27 _ qq248 (@Tropic.checked qq6 qq52 _ 63 rfl rfl) :);
                                                                       have qq261 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq249 qq255) qq260 :); (Tropic.Mag.finish _ _ qq261 :) :);
                                                                       have qq263 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq6 qq52 26 qq44 63 rfl rfl) qq262 :); have qq264 := (Tropic.Lin.times _ _ _ _
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 26))) qq263 2 :); have qq290 := (fun (qq265 : Tropic.Cmp qq6 qq20 qq14 qq46) =>
                                                                       have qq266 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 14 qq14 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 32 qq46 63 rfl rfl) qq265 qq152
                                                                       (Tropic.Mag.twoMark qq6 qq69) :); have qq286 := (Tropic.Mag.plus _ _ _ _ qq266 _ (Tropic.Mag.plus _ _ _ _ qq229 _ qq285) :);
                                                                       have qq287 := (Tropic.Mag.plus _ _ _ _ qq224 _ (Tropic.Mag.plus _ _ _ _ qq227 _ qq286) :); have qq288 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                       (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 12 qq30 63 rfl rfl) qq1 qq27 _ qq287 (@Tropic.checked qq6 qq52 _ 63 rfl rfl) :);
                                                                       have qq289 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq288 qq255) qq260 :); (Tropic.Mag.finish _ _ qq289 :) :);
                                                                       have qq291 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq6 qq52 32 qq46 63 rfl rfl) qq290 :); have qq292 := (Tropic.Lin.times _ _ _ _
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32))) qq291 2 :); have qq298 := (fun (qq218 : ¬Tropic.Cmp qq6 qq20 qq14 qq34) =>
                                                                       have qq293 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq6 qq52 4 qq34 63 rfl rfl) qq218 :); have qq294 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 63 4))) qq293 4 :); have qq295 := (Tropic.Lin.plus _ _ _ _ _ qq264 _ (Tropic.Lin.plus _ _ _ _ _ qq292 _ qq294) :);
                                                                       have qq296 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq222 _ qq208) _ qq295 :); (Tropic.Lin.finish qq6 qq52 false qq14 true (Tropic.Pack.spot
                                                                       (Nat.pow 63 14)) (Tropic.spot_intro qq6 qq52 14 qq14 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 26)) (Tropic.Pack.spot (Nat.pow 63 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 28)))) 2)
                                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 33)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                       (Tropic.Pack.spot (Nat.pow 63 10)) 1)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 28)) (Tropic.Pack.spot (Nat.pow 63 33)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 34)))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                       (Nat.pow 63 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 34)) 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 32)) (Tropic.Pack.spot (Nat.pow 63 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 27)))) 2) (Tropic.Pack.times
                                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 4)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 9)) 1))) 2))))
                                                                       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 10))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 63 26))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 63 4))) 4)))) qq296 0 (@Tropic.checked qq6 qq52 _ 63 rfl rfl) qq152 :) :); have qq300 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                       (Tropic.spot_intro qq6 qq52 14 qq14 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 4 qq34 63 rfl rfl) (Classical.byContradiction qq298) qq152
                                                                       (Tropic.Mag.twoMark qq6 qq299) :); have qq301 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 15 qq17 63 rfl rfl) _ _
                                                                       (Tropic.spot_intro qq6 qq52 6 qq8 63 rfl rfl) qq216 qq95 (Tropic.Mag.twoMark qq6 qq299) :); have qq302 := (Tropic.Mag.plus _ _ _ _
                                                                       (@Tropic.Mag.weak qq6 qq52 _ qq20 qq12 _ (Tropic.spot_intro qq6 qq52 2 qq12 63 rfl rfl) qq18 _ (Tropic.spot_intro qq6 qq52 1 qq18 63 rfl rfl)
                                                                       (Tropic.Step.promo_cmp _ _ _ _ qq4) qq81 (@Tropic.Mag.twoMark qq6 _)) _ (Tropic.Mag.plus _ _ _ _ qq300 _ qq301) :); have qq303 := (Tropic.Mag.plus _ _ _ _
                                                                       (@Tropic.Mag.plus qq6 qq52 _ _ (@Tropic.Mag.plus qq6 qq52 _ _ (@Tropic.Mag.ofUnit qq6 qq52 _ _ qq73) _ (@Tropic.Mag.ofUnit qq6 qq52 _ _
                                                                       (Tropic.Mag.negUnit _ _ _ qq68))) _ (@Tropic.Mag.plus qq6 qq52 _ _ (@Tropic.Mag.ofUnit qq6 qq52 _ _ (Tropic.Mag.negUnit _ _ _ qq82)) _
                                                                       (@Tropic.Mag.ofUnit qq6 qq52 _ _ qq85))) _ (Tropic.Mag.plus _ _ _ _ qq217 _ qq302) :); have qq304 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                       (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 12 qq30 63 rfl rfl) qq1 qq27 _ qq303 (@Tropic.checked qq6 qq52 _ 63 rfl rfl) :);
                                                                       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq304 qq309) :) :); have qq312 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                       (Tropic.spot_intro qq6 qq52 6 qq8 63 rfl rfl) qq311 :); have qq313 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq17 _ qq139) (Tropic.Pack.spot
                                                                       (Nat.pow 63 6)) qq312 :); have qq374 := (fun (qq209 : Tropic.Cmp qq6 qq20 qq14 qq48) => have qq316 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                       (Tropic.spot_intro qq6 qq52 14 qq14 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 35 qq48 63 rfl rfl) qq209 qq152 (Tropic.Mag.twoMark qq6 qq71) :); have qq335 := (fun
                                                                       (qq333 : Tropic.Good qq6 true false qq48) => have qq334 := (Tropic.Step.sign_zero _ _ qq333 (@Iff.mp _ _ (@Tropic.Op.leSub qq6 qq47 qq43) (@And.left _ _ hs)) :);
                                                                       (Tropic.Step.cmp_link _ _ _ _ qq209 qq152 qq334 :) :); have qq337 := (fun (qq317 : ¬Tropic.Cmp qq6 qq20 qq48 qq43) =>
                                                                       have qq323 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq52 27 qq43 63 rfl rfl) qq317 :); have qq324 := (Tropic.Lin.plus _ _ _ _ _
                                                                       (Tropic.Lin.ofZero _ _ true qq48 _ qq322) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 27))) qq323 :); (Tropic.Lin.finish qq6 qq52 true qq48 false (Tropic.Pack.spot
                                                                       (Nat.pow 63 35)) (Tropic.spot_intro qq6 qq52 35 qq48 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 35)) (Tropic.Pack.spot (Nat.pow 63 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 36)))) (Tropic.Pack.times
                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 37)) (Tropic.Pack.spot (Nat.pow 63 38))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 63 36))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 39)) 1) (Tropic.Pack.swap
                                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 38)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 40)) (Tropic.Pack.spot (Nat.pow 63 39)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 36)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 27)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                       (Nat.pow 63 37)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 40))))) (Tropic.Lin.plus _ _ _ _ _ qq324 _ qq332) 0
                                                                       (@Tropic.checked qq6 qq52 _ 63 rfl rfl) qq335 :) :); have qq338 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 35 qq48 63 rfl rfl) _ _
                                                                       (Tropic.spot_intro qq6 qq52 27 qq43 63 rfl rfl) (Classical.byContradiction qq337) (Tropic.Step.cmp_link _ _ _ _ qq209 qq152) (Tropic.Mag.twoMark qq6 qq71) :);
                                                                       have qq354 := (fun (qq314 : Tropic.Cmp qq6 qq20 qq17 qq21) => have qq315 := (Tropic.Mag.plus _ _ _ _ qq91 _ (@Tropic.Mag.plus qq6 qq52 qq71 _
                                                                       (@Tropic.Mag.weak qq6 qq52 qq71 qq70 qq21 _ (Tropic.spot_intro qq6 qq52 17 qq21 63 rfl rfl) qq24 _ (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) (Params.mod_rd qq2)
                                                                       (@Tropic.Step.cmp_link qq6 qq20 qq17 qq21 qq314 qq95) qq96) _ qq107) :); have qq339 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq6 qq52 qq71 _
                                                                       (@Tropic.Mag.weak qq6 qq52 qq71 qq20 qq12 _ (Tropic.spot_intro qq6 qq52 2 qq12 63 rfl rfl) qq18 _ (Tropic.spot_intro qq6 qq52 1 qq18 63 rfl rfl)
                                                                       (Tropic.Step.promo_cmp _ _ _ _ qq4) qq81 (Tropic.Mag.twoMark qq6 qq71)) _ (@Tropic.Mag.weak qq6 qq52 qq71 qq20 qq17 _
                                                                       (Tropic.spot_intro qq6 qq52 15 qq17 63 rfl rfl) qq21 _ (Tropic.spot_intro qq6 qq52 17 qq21 63 rfl rfl) qq314 qq95 (Tropic.Mag.twoMark qq6 qq71))) _
                                                                       (Tropic.Mag.plus _ _ _ _ qq316 _ qq338) :); have qq340 := (Tropic.Mag.plus _ _ _ _ qq89 _ (Tropic.Mag.plus _ _ _ _ qq315 _ qq339) :);
                                                                       have qq341 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 12 qq30 63 rfl rfl) qq1 qq27 _ qq340
                                                                       (@Tropic.checked qq6 qq52 _ 63 rfl rfl) :); have qq351 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq341 qq345) qq350 :); (Tropic.Mag.finish _ _
                                                                       (Tropic.Mag.joinOut _ _ _ _ qq351 qq352) :) :); have qq355 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq6 qq52 17 qq21 63 rfl rfl) qq354 :);
                                                                       have qq359 := (fun (qq215 : ¬Tropic.Cmp qq6 qq20 qq17 qq42) => have qq356 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                       (Tropic.spot_intro qq6 qq52 25 qq42 63 rfl rfl) qq215 :); have qq357 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 17)) qq355 (Tropic.Pack.spot
                                                                       (Nat.pow 63 25)) qq356 :); (Tropic.Lin.finish qq6 qq52 false qq17 false (Tropic.Pack.spot (Nat.pow 63 15)) (Tropic.spot_intro qq6 qq52 15 qq17 63 rfl rfl)
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 24)) (Tropic.Pack.spot
                                                                       (Nat.pow 63 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 15))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 25))
                                                                       (Tropic.Pack.spot (Nat.pow 63 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 24)))))) (Tropic.Pack.spot (Nat.pow 63 6))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 63 17)) (Tropic.Pack.spot (Nat.pow 63 25)))) (Tropic.Lin.plus _ _ _ _ _ qq313 _ qq357) 0 (@Tropic.checked qq6 qq52 _ 63 rfl rfl) qq95 :) :); have qq362 := (fun
                                                                       (qq214 : Tropic.Good qq6 true false qq42) => have qq360 := (Tropic.Step.sign_zero _ _ qq214 (@Iff.mp _ _ (@Tropic.Op.leSub qq6 qq16 qq21) (@Params.diff_le qq2 p)) :);
                                                                       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq359) qq95 qq360 :) :); have qq364 := (fun (qq210 : ¬Tropic.Cmp qq6 qq20 qq42 qq21) =>
                                                                       have qq211 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq52 17 qq21 63 rfl rfl) qq210 :); have qq212 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                       (Nat.pow 63 24)) qq133 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 17))) qq211 :); have qq213 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq6 qq52 _ qq42 _
                                                                       (@Tropic.Lin.radd qq6 qq52 qq42 _ (Tropic.spot_intro qq6 qq52 25 qq42 63 rfl rfl) qq21 _ (Tropic.spot_intro qq6 qq52 17 qq21 63 rfl rfl) qq16 _
                                                                       (Tropic.spot_intro qq6 qq52 24 qq16 63 rfl rfl) (@Tropic.Op.subRow qq6 qq16 qq21))) _ qq212 :); (Tropic.Lin.finish qq6 qq52 true qq42 false (Tropic.Pack.spot
                                                                       (Nat.pow 63 25)) (Tropic.spot_intro qq6 qq52 25 qq42 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 25))
                                                                       (Tropic.Pack.spot (Nat.pow 63 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 24)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 24)) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 63 17))))) qq213 0 (@Tropic.checked qq6 qq52 _ 63 rfl rfl) qq362 :) :); have qq365 := (Tropic.Step.cmp_link _ _ _ _
                                                                       (Classical.byContradiction qq359) qq95 :); have qq366 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq364) qq365 :);
                                                                       have qq367 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 17 qq21 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl)
                                                                       (Params.mod_rd qq2) qq366 qq96 :); have qq368 := (Tropic.Mag.plus _ _ _ _ qq367 _ (@Tropic.Mag.plus qq6 qq52 qq71 _ qq107 _ (@Tropic.Mag.weak qq6 qq52 qq71 qq20 qq12 _
                                                                       (Tropic.spot_intro qq6 qq52 2 qq12 63 rfl rfl) qq18 _ (Tropic.spot_intro qq6 qq52 1 qq18 63 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq4) qq81
                                                                       (Tropic.Mag.twoMark qq6 qq71))) :); have qq369 := (Tropic.Mag.plus _ _ _ _ qq368 _ (@Tropic.Mag.plus qq6 qq52 qq71 _ (@Tropic.Mag.plus qq6 qq52 qq71 _
                                                                       (@Tropic.Mag.weak qq6 qq52 qq71 qq20 qq17 _ (Tropic.spot_intro qq6 qq52 15 qq17 63 rfl rfl) qq42 _ (Tropic.spot_intro qq6 qq52 25 qq42 63 rfl rfl)
                                                                       (Classical.byContradiction qq359) qq95 (Tropic.Mag.twoMark qq6 qq71)) _ (@Tropic.Mag.weak qq6 qq52 qq71 qq20 qq42 _
                                                                       (Tropic.spot_intro qq6 qq52 25 qq42 63 rfl rfl) qq21 _ (Tropic.spot_intro qq6 qq52 17 qq21 63 rfl rfl) (Classical.byContradiction qq364) qq365
                                                                       (Tropic.Mag.twoMark qq6 qq71))) _ (Tropic.Mag.plus _ _ _ _ qq316 _ qq338)) :); have qq370 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq6 qq52 qq71 _ qq75 _
                                                                       (@Tropic.Mag.plus qq6 qq52 qq71 _ (@Tropic.Mag.plus qq6 qq52 qq71 _ qq83 _ (Tropic.Mag.ofUnit _ _ qq71 _ qq85)) _
                                                                       (@Tropic.Mag.plus qq6 qq52 qq71 _ qq87 _ qq91))) _ qq369 :); have qq371 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) _ _
                                                                       (Tropic.spot_intro qq6 qq52 12 qq30 63 rfl rfl) qq1 qq27 _ qq370 (@Tropic.checked qq6 qq52 _ 63 rfl rfl) :); have qq372 := (Tropic.Mag.joinOut _ _ _ _
                                                                       (Tropic.Mag.joinOut _ _ _ _ qq371 qq345) qq350 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq372 qq352) :) :);
                                                                       have qq375 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq6 qq52 35 qq48 63 rfl rfl) qq374 :); have qq376 := (Tropic.Lin.times _ _ _ _
                                                                       (Tropic.Pack.spot (Nat.pow 63 35)) qq375 2 :); have qq377 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq14 _ qq117) _
                                                                       (Tropic.Lin.plus _ _ _ _ _ qq208 _ qq376) :); have qq452 := (fun (qq19 : Tropic.Cmp qq6 qq20 qq17 qq21) => have qq97 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                       (Tropic.spot_intro qq6 qq52 17 qq21 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) (Params.mod_rd qq2) (Tropic.Step.cmp_link _ _ _ _ qq19 qq95) qq96 :);
                                                                       have qq108 := (Tropic.Mag.plus _ _ _ _ qq91 _ (Tropic.Mag.plus _ _ _ _ qq97 _ qq107) :); have qq379 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                       (Tropic.spot_intro qq6 qq52 15 qq17 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 17 qq21 63 rfl rfl) qq19 qq95 (Tropic.Mag.twoMark qq6 qq71) :); have qq396 := (fun
                                                                       (qq378 : Tropic.Cmp qq6 qq20 qq14 qq44) => have qq386 := (fun (qq384 : Tropic.Good qq6 true false qq44) => have qq385 := (Tropic.Step.sign_zero _ _ qq384 (@Iff.mp _ _
                                                                       (@Tropic.Op.leSub qq6 _ qq43) (@And.right _ _ (@And.right _ _ hs))) :); (Tropic.Step.cmp_link _ _ _ _ qq378 qq152 qq385 :) :); have qq388 := (fun
                                                                       (qq380 : ¬Tropic.Promo qq6 true qq44 qq43) => have qq381 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 27 qq43 63 rfl rfl) qq380 :);
                                                                       have qq382 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 27))) qq381 (Tropic.Pack.spot (Nat.pow 63 28)) qq237 :);
                                                                       have qq383 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq6 qq52 _ qq44 _ (@Tropic.Lin.radd qq6 qq52 qq44 _ (Tropic.spot_intro qq6 qq52 26 qq44 63 rfl rfl) qq43 _
                                                                       (Tropic.spot_intro qq6 qq52 27 qq43 63 rfl rfl) _ _ qq232 (@Tropic.Op.subRow qq6 _ qq43))) _ qq382 :); (Tropic.Lin.finish qq6 qq52 true qq44 false (Tropic.Pack.spot
                                                                       (Nat.pow 63 26)) (Tropic.spot_intro qq6 qq52 26 qq44 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 26))
                                                                       (Tropic.Pack.spot (Nat.pow 63 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 28)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 27)))
                                                                       (Tropic.Pack.spot (Nat.pow 63 28)))) qq383 0 (@Tropic.checked qq6 qq52 _ 63 rfl rfl) qq386 :) :); have qq389 := (Tropic.Step.promo_cmp _ _ _ _
                                                                       (Classical.byContradiction qq388) :); have qq390 := (Tropic.Mag.weak _ _ _ qq20 _ _ (Tropic.spot_intro qq6 qq52 26 qq44 63 rfl rfl) _ _
                                                                       (Tropic.spot_intro qq6 qq52 27 qq43 63 rfl rfl) qq389 (Tropic.Step.cmp_link _ _ _ _ qq378 qq152) (Tropic.Mag.twoMark qq6 qq71) :); have qq391 := (Tropic.Mag.plus _ _ _ _
                                                                       (@Tropic.Mag.plus qq6 qq52 qq71 _ (@Tropic.Mag.weak qq6 qq52 qq71 qq20 qq12 _ (Tropic.spot_intro qq6 qq52 2 qq12 63 rfl rfl) qq18 _
                                                                       (Tropic.spot_intro qq6 qq52 1 qq18 63 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq4) qq81 (Tropic.Mag.twoMark qq6 qq71)) _ (@Tropic.Mag.weak qq6 qq52 qq71 qq20 qq14 _
                                                                       (Tropic.spot_intro qq6 qq52 14 qq14 63 rfl rfl) qq44 _ (Tropic.spot_intro qq6 qq52 26 qq44 63 rfl rfl) qq378 qq152 (Tropic.Mag.twoMark qq6 qq71))) _
                                                                       (Tropic.Mag.plus _ _ _ _ qq379 _ qq390) :); have qq392 := (Tropic.Mag.plus _ _ _ _ qq89 _ (Tropic.Mag.plus _ _ _ _ qq108 _ qq391) :);
                                                                       have qq393 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 12 qq30 63 rfl rfl) qq1 qq27 _ qq392
                                                                       (@Tropic.checked qq6 qq52 _ 63 rfl rfl) :); have qq394 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq393 qq345) qq350 :); (Tropic.Mag.finish _ _
                                                                       (Tropic.Mag.joinOut _ _ _ _ qq394 qq352) :) :); have qq397 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq6 qq52 26 qq44 63 rfl rfl) qq396 :);
                                                                       have qq398 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 26))) qq397 2 :); have qq423 := (fun (qq399 : Tropic.Cmp qq6 qq20 qq14 qq49) =>
                                                                       have qq400 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 14 qq14 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 37 qq49 63 rfl rfl) qq399 qq152
                                                                       (Tropic.Mag.twoMark qq6 qq71) :); have qq418 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq6 qq52 qq71 _ (@Tropic.Mag.weak qq6 qq52 qq71 qq20 qq12 _
                                                                       (Tropic.spot_intro qq6 qq52 2 qq12 63 rfl rfl) qq18 _ (Tropic.spot_intro qq6 qq52 1 qq18 63 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq4) qq81
                                                                       (Tropic.Mag.twoMark qq6 qq71)) _ qq379) _ (Tropic.Mag.plus _ _ _ _ qq400 _ qq417) :); have qq419 := (Tropic.Mag.plus _ _ _ _ qq89 _
                                                                       (Tropic.Mag.plus _ _ _ _ qq108 _ qq418) :); have qq420 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) _ _
                                                                       (Tropic.spot_intro qq6 qq52 12 qq30 63 rfl rfl) qq1 qq27 _ qq419 (@Tropic.checked qq6 qq52 _ 63 rfl rfl) :); have qq421 := (Tropic.Mag.joinOut _ _ _ _
                                                                       (Tropic.Mag.joinOut _ _ _ _ qq420 qq345) qq350 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq421 qq352) :) :);
                                                                       have qq424 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq6 qq52 37 qq49 63 rfl rfl) qq423 :); have qq425 := (Tropic.Lin.times _ _ _ _
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 37))) qq424 4 :); have qq430 := (fun (qq109 : ¬Tropic.Cmp qq6 qq20 qq14 qq51) =>
                                                                       have qq426 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq6 qq52 40 qq51 63 rfl rfl) qq109 :); have qq427 := (Tropic.Lin.times _ _ _ _
                                                                       (Tropic.Pack.spot (Nat.pow 63 40)) qq426 2 :); have qq428 := (Tropic.Lin.plus _ _ _ _ _ qq398 _ (Tropic.Lin.plus _ _ _ _ _ qq425 _ qq427) :);
                                                                       (Tropic.Lin.finish qq6 qq52 false qq14 true (Tropic.Pack.spot (Nat.pow 63 14)) (Tropic.spot_intro qq6 qq52 14 qq14 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 35))
                                                                       (Tropic.Pack.spot (Nat.pow 63 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 36))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 63 26)) (Tropic.Pack.spot (Nat.pow 63 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 28)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 33)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 10)) 1)))) 2)
                                                                       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 28)) (Tropic.Pack.spot (Nat.pow 63 33))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 63 34)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 14)) 1)
                                                                       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 34)) 2)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 37))
                                                                       (Tropic.Pack.spot (Nat.pow 63 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 36)))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
                                                                       (Tropic.Pack.spot (Nat.pow 63 39)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 38)) 2))) 2) (Tropic.Pack.times (Tropic.Pack.swap
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 40)) (Tropic.Pack.spot (Nat.pow 63 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 36))))) 2))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 10))) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 35)) 2)))
                                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 26))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 63 37))) 4) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 40)) 2)))) (Tropic.Lin.plus _ _ _ _ _ qq377 _ qq428) 0
                                                                       (@Tropic.checked qq6 qq52 _ 63 rfl rfl) qq152 :) :); have qq431 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 14 qq14 63 rfl rfl) _ _
                                                                       (Tropic.spot_intro qq6 qq52 40 qq51 63 rfl rfl) (Classical.byContradiction qq430) qq152 (Tropic.Mag.twoMark qq6 qq71) :); have qq441 := (fun
                                                                       (qq439 : Tropic.Good qq6 true false qq51) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq430) qq152 (Tropic.Step.sign_zero _ _ qq439 qq330) :);
                                                                       have qq443 := (fun (qq432 : ¬Tropic.Cmp qq6 qq20 qq51 qq43) => have qq437 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                       (Tropic.spot_intro qq6 qq52 27 qq43 63 rfl rfl) qq432 :); have qq438 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq6 qq52 _ qq51 _ qq322) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 63 27))) qq437 :); (Tropic.Lin.finish qq6 qq52 true qq51 false (Tropic.Pack.spot (Nat.pow 63 40))
                                                                       (Tropic.spot_intro qq6 qq52 40 qq51 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 63 35)) (Tropic.Pack.spot (Nat.pow 63 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 36)))) (Tropic.Pack.times (Tropic.Pack.swap
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 37)) (Tropic.Pack.spot (Nat.pow 63 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 36))))) 2))
                                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 39)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                       (Nat.pow 63 38)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 40)) (Tropic.Pack.spot (Nat.pow 63 39))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 63 36)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 27)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 35))) (Tropic.Pack.times
                                                                       (Tropic.Pack.spot (Nat.pow 63 37)) 2))) (Tropic.Lin.plus _ _ _ _ _ qq438 _ qq436) 0 (@Tropic.checked qq6 qq52 _ 63 rfl rfl) qq441 :) :);
                                                                       have qq444 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq430) qq152 :); have qq445 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                       (Tropic.spot_intro qq6 qq52 40 qq51 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 27 qq43 63 rfl rfl) (Classical.byContradiction qq443) qq444
                                                                       (Tropic.Mag.twoMark qq6 qq71) :); have qq446 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq6 qq52 qq71 _ (@Tropic.Mag.weak qq6 qq52 qq71 qq20 qq12 _
                                                                       (Tropic.spot_intro qq6 qq52 2 qq12 63 rfl rfl) qq18 _ (Tropic.spot_intro qq6 qq52 1 qq18 63 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq4) qq81
                                                                       (Tropic.Mag.twoMark qq6 qq71)) _ (@Tropic.Mag.weak qq6 qq52 qq71 qq20 qq17 _ (Tropic.spot_intro qq6 qq52 15 qq17 63 rfl rfl) qq21 _
                                                                       (Tropic.spot_intro qq6 qq52 17 qq21 63 rfl rfl) qq19 qq95 (Tropic.Mag.twoMark qq6 qq71))) _ (Tropic.Mag.plus _ _ _ _ qq431 _ qq445) :);
                                                                       have qq447 := (Tropic.Mag.plus _ _ _ _ qq89 _ (Tropic.Mag.plus _ _ _ _ qq108 _ qq446) :); have qq449 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                       (Tropic.spot_intro qq6 qq52 9 qq24 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 12 qq30 63 rfl rfl) qq1 qq27 _ qq447 qq448 :); have qq450 := (Tropic.Mag.joinOut _ _ _ _
                                                                       (Tropic.Mag.joinOut _ _ _ _ qq449 qq345) qq350 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq450 qq352) :) :);
                                                                       have qq459 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq6 qq52 17 qq21 63 rfl rfl) qq452 :); have qq464 := (fun
                                                                       (qq458 : ¬Tropic.Cmp qq6 qq20 qq17 qq42) => have qq460 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq6 qq52 25 qq42 63 rfl rfl) qq458 :);
                                                                       have qq461 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 17)) qq459 (Tropic.Pack.spot (Nat.pow 63 25)) qq460 :); (Tropic.Lin.finish qq6 qq52 false qq17 false
                                                                       (Tropic.Pack.spot (Nat.pow 63 15)) (Tropic.spot_intro qq6 qq52 15 qq17 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 24)) (Tropic.Pack.spot (Nat.pow 63 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 15)))))
                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 25)) (Tropic.Pack.spot (Nat.pow 63 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 63 24)))))) (Tropic.Pack.spot (Nat.pow 63 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 17)) (Tropic.Pack.spot (Nat.pow 63 25))))
                                                                       (Tropic.Lin.plus _ _ _ _ _ qq313 _ qq461) 0 qq462 qq95 :) :); have qq467 := (fun (qq457 : Tropic.Good qq6 true false qq42) =>
                                                                       have qq465 := (Tropic.Step.sign_zero _ _ qq457 (@Iff.mp _ _ (@Tropic.Op.leSub qq6 qq16 qq21) (@Params.diff_le qq2 p)) :); (Tropic.Step.cmp_link _ _ _ _
                                                                       (Classical.byContradiction qq464) qq95 qq465 :) :); have qq469 := (fun (qq453 : ¬Tropic.Cmp qq6 qq20 qq42 qq21) => have qq454 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                       (Tropic.spot_intro qq6 qq52 17 qq21 63 rfl rfl) qq453 :); have qq455 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 24)) qq133 (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 63 17))) qq454 :); have qq456 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq6 qq52 _ qq42 _ (@Tropic.Lin.radd qq6 qq52 qq42 _
                                                                       (Tropic.spot_intro qq6 qq52 25 qq42 63 rfl rfl) qq21 _ (Tropic.spot_intro qq6 qq52 17 qq21 63 rfl rfl) qq16 _ (Tropic.spot_intro qq6 qq52 24 qq16 63 rfl rfl)
                                                                       (@Tropic.Op.subRow qq6 qq16 qq21))) _ qq455 :); (Tropic.Lin.finish qq6 qq52 true qq42 false (Tropic.Pack.spot (Nat.pow 63 25))
                                                                       (Tropic.spot_intro qq6 qq52 25 qq42 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 25)) (Tropic.Pack.spot
                                                                       (Nat.pow 63 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 24)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 24)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 63 17))))) qq456 0 (@Tropic.checked qq6 qq52 _ 63 rfl rfl) qq467 :) :); have qq470 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq464) qq95 :);
                                                                       have qq471 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq469) qq470 :); have qq472 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                       (Tropic.spot_intro qq6 qq52 15 qq17 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 25 qq42 63 rfl rfl) (Classical.byContradiction qq464) qq95
                                                                       (Tropic.Mag.rootMark qq6 qq20) :); have qq473 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 25 qq42 63 rfl rfl) _ _
                                                                       (Tropic.spot_intro qq6 qq52 17 qq21 63 rfl rfl) (Classical.byContradiction qq469) qq470 (Tropic.Mag.rootMark qq6 qq20) :); have qq475 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                       (Tropic.spot_intro qq6 qq52 17 qq21 63 rfl rfl) _ _ (Tropic.spot_intro qq6 qq52 15 qq17 63 rfl rfl) qq452 qq471 _ (Tropic.Mag.plus _ _ _ _ qq472 _ qq473) qq474 :);
                                                                       (Tropic.Mag.finish _ _ qq475 :) :); have qq477 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq52 1 qq18 63 rfl rfl) qq476 :);
                                                                       have qq480 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 1))) qq477 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 0))) qq479 :);
                                                                       have qq482 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq12 _ qq481) _ qq480 :); have qq493 := (fun (qq483 : Tropic.Good qq6 true true qq12) =>
                                                                       Tropic.Step.prod_nz _ qq9 _ _ (Tropic.Op.divRow qq6 qq9 qq11) qq67 qq80 (Tropic.Step.sign_zero _ _ qq491 qq483) :);
                                                                       (Tropic.Lin.finish qq6 qq52 true qq12 true (Tropic.Pack.spot (Nat.pow 63 2)) (@Tropic.spot_intro _ _ 2 _ 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 0)) (Tropic.Pack.spot (Nat.pow 63 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2)))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 0))))) qq482 0 (@Tropic.checked qq6 qq52 _ 63 rfl rfl) qq493 :)
                                                                     exact Classical.byContradiction qq495)) o r) c, ?_⟩
  unfold Plates.branch₂
  rw [q,Params.liftPow,z.atPrime_add,z.breeze.fly₂_add hs hp c t,z.atPrime_mul,
    z.breeze.fly₂_mul hs hp (z.flies_pow ..) (flies_next i), ← z.air_power hs hp]

theorem ver₂ {A} (a : z.OK A) :
    (z.ver₂ s p A).image (z.knot₂ U s p) ≤ z.knot₂ U s p := by
  rw [← z.air_vertical hs hp a]
  exact u.branch₂ hs hp ((z.okB_vert _).mpr a) (z.fliesV (a.integralAt p) s .canon)

end Sync
end OAI.NumberTheory.RankCircuits.Square
