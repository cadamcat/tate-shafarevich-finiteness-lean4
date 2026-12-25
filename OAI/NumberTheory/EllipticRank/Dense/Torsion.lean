-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.HX.Quotient
public import OAI.NumberTheory.EllipticRank.HX.Matrix
public import OAI.NumberTheory.EllipticRank.HX.Scalar

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ} {s : Obs G}
variable {X Y Z : C.Obj} {I J : NSA.Obj.{0}} [G.Small I] [G.Small J]

namespace Dense
namespace Runner
variable {n : ℕˢ}

def num (n : ℕˢ) (hn : G.Mod n) : G.Integer :=
  ⟨n, by change G.Mod (↑(↑n : ℤˢ)); simpa⟩

lemma legal_num : Legal (@num G) := by unfold num; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_subtype_mk (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))

lemma val_lt (i : HFin n) : hval i < n := by (suffices q0 : ∀ {n : ℕ} (i : Fin n), i.val < n from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                                   (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q18 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2
                                                   (q6.run i))) (q8 : Rep q6.stage i q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage)
                                                   (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q7 q9 q8 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q10 :);
                                                   have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 i).val) (@Transfer.Prog.models_empty q6.stage) q11 :); have q13 := (Transfer.Prog.models_push _
                                                   (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) q12 (Rep.reidx q3 q6) :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q13 :); have q16 := (fun
                                                   (q15 : ShelfModel.Sample) => @q0 (q2 (q6.run q15)) (q7 q15) :); (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q14 q16) :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q18 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
                                                 exact Transfer.doneClose _ _ q21); clear n val_lt i; intro n i); exact i.isLt
lemma mod_val (i : HFin n) (hn : G.Mod n) : G.Mod (hval i) := by
  have h : (hval i : ℝˢ) < n := by exact_mod_cast val_lt i
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (hval i)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 (hnatCast n) q2) }) 3 (Tropic.Op.sub q5
     (hnatCast n) q2) 7 rfl rfl
   have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 (hnatCast n) q2) }) 1 q2 7 rfl rfl
   have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 (hnatCast n) q2) }) 2 (hnatCast n) 7 rfl rfl
   have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (Tropic.Op.subRow q5 (hnatCast n) q2)
   have q14 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q13)
   have q17 := fun (q15 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 (hnatCast n) q2)) => Iff.mp (Tropic.Op.ltNot q5 q2 (hnatCast n)) h (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q2) (@Tropic.Step.sign_cover q5 _ q15))
   have q18 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ q10 (Classical.byContradiction q17)
   have q26 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 (hnatCast n) q2) }) 0 q6 7 rfl rfl
   have q29 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 (hnatCast n) q2) }) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q31 := fun (q1 : ¬Scale.Mod G q2) => have q22 := (fun (q20 : Tropic.Good q5 true true q2) => have q21 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hval i)) q20 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1 q21 :) :);
     have q24 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (hnatCast n)) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q9) (Tropic.Pack.spot
     (Nat.pow 7 3)) q18 :); (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 (hnatCast n) q2) }) true q2 true
     (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q19) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q22 :) :);
     have q25 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q26 hn q25 (Tropic.Mag.rootMark q5 (Scale.v G)) :);
     have q28 := (Tropic.Mag.plus _ _ _ _ q27 _ (@Tropic.Mag.weak q5 _ _ _ q2 _ q11 _ _ q12 (Classical.byContradiction q24) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :);
     have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ q11 q1 q8 _ q28 q29 :); (Tropic.Mag.finish _ _ q30 :)
   exact Classical.byContradiction q31)

end Runner

scoped instance : SMul G.Integer (X.El s) := ⟨fun a x => Hom.scalar X a x⟩
scoped instance : SMul G.Integer (X ⟶ₕ Y) := ⟨fun a f => (Hom.scalar Y a).comp f⟩

lemma smul_el (a : G.Integer) (x : X.El s) : a • x = Hom.scalar X a x := rfl

@[simp] lemma smul_apply (a : G.Integer) (f : X ⟶ₕ Y) (x : X.El s) :
    (a • f) x = a • f x := Hom.comp_apply ..

@[simp] lemma map_smul (a : G.Integer) (f : X ⟶ₕ Y) (x : X.El s) :
    f (a • x) = a • f x := f.scalar_natural_apply ..

scoped instance : Module G.Integer (X.El s) where
  one_smul := by simp [smul_el]
  mul_smul := by simp [smul_el]
  smul_zero := by simp [smul_el]
  smul_add := by simp [smul_el]
  add_smul := by simp [smul_el]
  zero_smul := by simp [smul_el]

scoped instance : Module G.Integer (X ⟶ₕ Y) where
  one_smul f := by ext; simp
  mul_smul a b f := by ext; simp [mul_smul]
  smul_zero a := by ext; simp
  smul_add a f g := by ext; simp [smul_add]
  add_smul a b f := by ext; simp [add_smul]
  zero_smul f := by ext; simp

lemma legal_hsmul : Legal (fun X Y : C.Obj =>
    (· • · : G.Integer → (X ⟶ₕ Y) → (X ⟶ₕ Y))) := by
  change Legal (fun _ _ a f => Hom.comp (Hom.scalar _ a) f)
  exact fun I =>
          plot_fun fun J r x a =>
            plot_fun fun J_1 r x_1 a =>
              plot_fun fun J_2 r_1 x_2 a =>
                plot_fun fun J_3 r_2 x_3 a =>
                  Plot.app
                    (Plot.app
                      (Plot.app
                        (Plot.app
                          (Plot.app (Hom.legal_comp J_3)
                            (Plot.app (Plot.asLegal ‹Plot x› J_3)
                              (Plot.app (legal_ieval_const r J_3)
                                (Plot.app (legal_ieval_const r_1 J_3)
                                  (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))
                          (Plot.app (Plot.asLegal ‹Plot x_1› J_3)
                            (Plot.app (legal_ieval_const r_1 J_3)
                              (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))
                        (Plot.app (Plot.asLegal ‹Plot x_1› J_3)
                          (Plot.app (legal_ieval_const r_1 J_3)
                            (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))
                      (Plot.app
                        (Plot.app (Hom.legal_scalar J_3)
                          (Plot.app (Plot.asLegal ‹Plot x_1› J_3)
                            (Plot.app (legal_ieval_const r_1 J_3)
                              (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))
                        (Plot.app (Plot.asLegal ‹Plot x_2› J_3)
                          (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))
                    ‹Plot x_3›

lemma legal_esmul : Legal (fun X : C.Obj =>
    (· • · : G.Integer → X.El s → X.El s)) := by
  change Legal (fun (X : C.Obj) a (x : X.El s) => Hom.scalar X a x)
  exact fun I =>
          plot_fun fun J r x a =>
            plot_fun fun J_1 r x_1 a =>
              plot_fun fun J_2 r_1 x_2 a =>
                Plot.app
                  (Plot.app
                    (Plot.app
                      (Plot.app (Hom.legal_apply J_2)
                        (Plot.app (Plot.asLegal ‹Plot x› J_2)
                          (Plot.app (legal_ieval_const r J_2)
                            (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))
                      (Plot.app (Plot.asLegal ‹Plot x› J_2)
                        (Plot.app (legal_ieval_const r J_2)
                          (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))
                    (Plot.app
                      (Plot.app (Hom.legal_scalar J_2)
                        (Plot.app (Plot.asLegal ‹Plot x› J_2)
                          (Plot.app (legal_ieval_const r J_2)
                            (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))
                      (Plot.app (Plot.asLegal ‹Plot x_1› J_2)
                        (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))
                  ‹Plot x_2›

@[simp] lemma fst_smul (a : G.Integer) (x : (X ×ₕ Y).El s) :
    (a • x).fst = a • x.fst := by rw [← Hom.fst_apply,Dense.map_smul,Hom.fst_apply]

@[simp] lemma snd_smul (a : G.Integer) (x : (X ×ₕ Y).El s) :
    (a • x).snd = a • x.snd := by rw [← Hom.snd_apply,Dense.map_smul,Hom.snd_apply]

@[simp] lemma eval_smul {W : I → C.Obj} (a : G.Integer) (x : (Obj.pi W).El s) (i : I) :
    (a • x).eval i = a • x.eval i := map_smul ..

@[simp] lemma entry_smul {W : I → C.Obj} {Z : J → C.Obj} (a : G.Integer)
    (f : Obj.pi Z ⟶ₕ Obj.pi W) (i j) :
    (a • f).entry i j = a • f.entry i j := by ext; simp [Hom.entry_apply]

lemma smul_mem (a : G.Integer) {x : X.El s} {U : X.Sub} (h : x ∈ₕ U) :
    a • x ∈ₕ U := by
  rw [← U.proj_eq_zero, map_smul, U.proj_eq_zero.mpr h, smul_zero]

/-- No torsion for nonzero small integers (so they act invertibly). -/
class Flat (X : C.Obj) : Prop where
  inj {a : G.Integer} (h : a ≠ 0) : (Hom.scalar X a).Injective

namespace Flat
variable [Flat X]

lemma smul_inj {a : G.Integer} (h : a ≠ 0) {x y : X.El s} (e : a • x = a • y) :
    x = y := inj h e

lemma unsmul {a : G.Integer} (h : a ≠ 0) (x : X.El s) : ∃ y, a • y = x :=
  ((inj h).bijective le_rfl).2 x

instance [Flat Y] : Flat (X ×ₕ Y) where
  inj {a} h := by
    rw [Hom.injective_iff_top]
    intro x y he
    change a • x = a • y at he
    ext
    · exact smul_inj h (by simpa using congrArg El.fst he)
    · exact smul_inj h (by simpa using congrArg El.snd he)

instance : Flat (X.pow I) where
  inj {a} h := by
    rw [Hom.injective_iff_top]
    intro x y he
    change a • x = a • y at he
    ext i
    exact smul_inj h (by simpa using congrArg (·.eval i) he)

instance (U : X.Sub) : Flat U.obj where
  inj {a} h _ _ _ he := U.inc_injective (smul_inj h (by rw [← map_smul, ← map_smul]; exact congrArg _ he))

instance (U : X.Sub) : Flat U.quo where
  inj {a} h := by
    suffices hh : (Hom.scalar U.quo a).Surjective from (hh.bijective le_rfl).1
    intro s x
    obtain ⟨x,rfl⟩ := U.proj_surjective x
    obtain ⟨y,rfl⟩ := unsmul h x
    exact ⟨_,(map_smul ..).symm⟩

lemma unsmul_mem {a : G.Integer} (h : a ≠ 0) {x : X.El s} {U : X.Sub} (hx : a • x ∈ₕ U) :
    x ∈ₕ U := by
  rw [← U.proj_eq_zero] at hx ⊢
  exact smul_inj h (by rw [← map_smul,hx,smul_zero])

end Flat
end Dense
end OAI.NumberTheory.RankCircuits.HX
