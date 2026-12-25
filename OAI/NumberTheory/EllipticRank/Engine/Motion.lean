-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.Kernel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

namespace Tick

variable (d e : Tick G) (U V : H.model.Zone A)

/-- Image under tick. -/
def push : H.model.Zone A :=
  Band.byTop (H := H) (fun a => ∃ b, b ∈ₕ U ∧ d.run b = a)

theorem push_zone (E : H.Ticket A) : d.push (H.zone E) = (H.zone (E.move d.mod)) :=
  Band.byTop_eq (U := H.band (E.move d.mod)) (mem_move E d)

theorem mem_push (a : H.model.Pin o A) :
    a ∈ₕ d.push U ↔ ∃ b, b ∈ₕ U ∧ d.run b = a := by
  obtain ⟨E,rfl⟩ := H.rep_zone U; rw [push_zone]; exact mem_move E d a

theorem legal_push : Legal (@push _ _ _ _ H) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → K.Wire), Plot x → ∀ (x_1 : Obj.El ↑I → Tick G), Plot x_1 → ∀ (x_2 : (i : Obj.El ↑I) → (model H).Zone (x i)), Plot x_2 → Plot fun i => push (x_1 i) (x_2 i) from fun I => plot_fun fun J r x a =>
    plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I A hA d hd U hU => (?_ : Plot fun i => push (d i) (U i))
  obtain ⟨E,_,rfl⟩ := H.present_zone hU.asLegal
  simp only [push_zone]; exact Plot.app (Plot.app (legal_zone H I) hA) (Plot.app (Plot.app (Plot.app (Plot.app (Card.legal_move I) (Plot.app (H.legal_port I) hA)) (Plot.app (‹Legal E› I) (plot_id I))) (plot_val hd)) (plot_proof fun i => mod
    (d i)))

def ker : H.model.Zone A :=
  Band.byTop (H := H) (fun p => p ∈ₕ U ∧ d.run p = 0)

theorem ker_zone (E : H.Ticket A) : d.ker (H.zone E) = H.zone (H.kernel E d) :=
  Band.byTop_eq (U := H.band (H.kernel E d)) (d.mem_kernel E)

theorem legal_ker : Legal (@ker _ _ _ _ H) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → K.Wire), Plot x → ∀ (x_1 : Obj.El ↑I → Tick G), Plot x_1 → ∀ (x_2 : (i : Obj.El ↑I) → (model H).Zone (x i)), Plot x_2 → Plot fun i => ker (x_1 i) (x_2 i) from fun I => plot_fun fun J r x a =>
    plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I A hA d hd U hU => (?_ : Plot fun i => ker (d i) (U i))
  obtain ⟨E,_,rfl⟩ := H.present_zone hU.asLegal
  simp only [ker_zone]; exact Plot.app (Plot.app (legal_zone H I) hA) (Plot.app (Plot.app (Plot.app (legal_kernel H I) hA) (Plot.app (‹Legal E› I) (plot_id I))) hd)

@[simp] theorem mem_ker (a : H.model.Pin o A) :
    a ∈ₕ d.ker U ↔ a ∈ₕ U ∧ d.run a = 0 := by
  obtain ⟨E,rfl⟩ := H.rep_zone U
  rw [ker_zone]; exact d.mem_kernel E a

theorem rank : (d.push U).dim = U.dim - (d.ker U).dim := by
  obtain ⟨E,rfl⟩ := H.rep_zone U
  rw [ker_zone,push_zone]; exact d.dim_move E

/-- Relative preimage under tick. -/
def pull : H.model.Zone A :=
  Band.byTop (H := H) (fun a => a ∈ₕ U ∧ d.run a ∈ₕ V)

private theorem pull_formula (a : H.model.Pin o A) :
    a ∈ₕ U ⊓ (V ⊔ d.ker (U ⊔ V)) ↔ a ∈ₕ U ∧ d.run a ∈ₕ d.push V := by
  rw [Zone.mem_inf,Zone.mem_sup,mem_push]
  constructor
  · rintro ⟨h,b,k,c,l,rfl⟩
    exact ⟨h,b,k,by rw [run_add,((mem_ker ..).mp l).2, add_zero]⟩
  · rintro ⟨h,b,k,e⟩
    refine ⟨h,b,k,a-b,(mem_ker ..).mpr ⟨?_,by simp [e]⟩,by abel⟩
    exact Zone.mem_sup.mpr ⟨_,h,_,V.neg_mem k,by abel⟩

theorem pull_push : d.pull U (d.push V) = U ⊓ (V ⊔ d.ker (U ⊔ V)) := by
  apply Band.byTop_eq
  exact pull_formula d U V

/-- Every zone an image; so `pull_push` suffices for all pullbacks. -/
theorem push_back (E : H.Ticket A) : d.push (H.zone (E.move d.neg_mod)) = (H.zone E) := by
  rw [push_zone,Card.back]

@[simp] theorem mem_pull (a : H.model.Pin o A) :
    a ∈ₕ d.pull U V ↔ a ∈ₕ U ∧ d.run a ∈ₕ V := by
  obtain ⟨E,rfl⟩ := H.rep_zone V
  rw [← d.push_back E,pull_push]
  exact pull_formula ..

theorem legal_pull : Legal (@pull _ _ _ _ H) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → K.Wire), Plot x → ∀ (x_1 : Obj.El ↑I → Tick G), Plot x_1 → ∀ (x_2 : (i : Obj.El ↑I) → (model H).Zone (x i)), Plot x_2 → ∀ (x_3 : (i : Obj.El ↑I) → (model H).Zone (x i)), Plot x_3 → Plot fun i =>
    pull (x_1 i) (x_2 i) (x_3 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => h J_3 (fun j => x (ieval r (ieval r_1 (ieval r_2 j)))) (Plot.reindex
    (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) (fun j => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) (fun j => x_2 (ieval r_2 j)) (Plot.reindex ‹Plot x_2› r_2) x_3 ‹Plot x_3›
  refine fun I A hA d hd U hU V hV => (?_ : Plot fun i => pull (d i) (U i) (V i))
  obtain ⟨E,h,e⟩ := H.present_zone hV.asLegal
  have k : V = fun i => (d i).push (H.zone ((E i).move (d i).neg_mod)) := by simp [push_back,e]
  rw [k]
  simp only [pull_push]
  exact Plot.app (Plot.app (Plot.app (Zone.legal_inf I) hA) hU)
          (Plot.app
            (Plot.app (Plot.app (Zone.legal_sup I) hA)
              (Plot.app (Plot.app (legal_zone H I) hA)
                (Plot.app
                  (Plot.app
                    (Plot.app (Plot.app (Card.legal_move I) (Plot.app (H.legal_port I) hA))
                      (Plot.app (h I) (plot_id I)))
                    (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => -ρ.2)
                      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty I)
                        (plot_val hd))))
                  (plot_proof fun i => neg_mod (d i)))))
            (Plot.app (Plot.app (Plot.app (legal_ker I) hA) hd)
              (Plot.app (Plot.app (Plot.app (Zone.legal_sup I) hA) hU)
                (Plot.app (Plot.app (legal_zone H I) hA)
                  (Plot.app
                    (Plot.app
                      (Plot.app (Plot.app (Card.legal_move I) (Plot.app (H.legal_port I) hA))
                        (Plot.app (h I) (plot_id I)))
                      (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => -ρ.2)
                        (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty I)
                          (plot_val hd))))
                    (plot_proof fun i => neg_mod (d i)))))))

theorem dim_pull : (d.pull U V).dim = U.dim - (d.push U).leak V := by
  have e : d.push (d.pull U V) = d.push U ⊓ V := by
    ext; simp only [Zone.mem_inf,mem_push,mem_pull]
    constructor
    · rintro ⟨a,⟨h,k⟩,rfl⟩; exact ⟨⟨a,h,rfl⟩,k⟩
    · rintro ⟨⟨a,h,rfl⟩,k⟩; exact ⟨a,⟨h,k⟩,rfl⟩
  have k : d.ker (d.pull U V) = d.ker U := by ext; simp +contextual
  rw [Zone.leak,← e,d.rank U,d.rank (d.pull U V),k]
  abel

section Tiny
variable (tiny : G.Tiny d.val)
include tiny

theorem tiny_push : d.push U = U := by
  have z : d.ker U = ⊥ := by
    apply le_antisymm _ bot_le
    intro o a k
    exact Zone.mem_bot.mpr (d.tiny_ker_zero tiny a ((mem_ker ..).mp k).2)
  apply Zone.eq_of_le_of_dim_ge
  · intro o a k
    obtain ⟨b,h,rfl⟩ := (mem_push ..).mp k
    exact d.run_mem U h
  · simp [rank,z]

theorem tiny_run_mem (a : H.model.Pin o A) : d.run a ∈ₕ U ↔ a ∈ₕ U := by
  refine ⟨fun h => ?_,d.run_mem U⟩
  rw [← d.tiny_push U tiny,mem_push] at h
  obtain ⟨b,k,l⟩ := h
  rwa [sub_eq_zero.mp (d.tiny_ker_zero tiny (a-b) (by simp [l]))]

end Tiny

private theorem congr_le (h : G.res d.val = G.res e.val) (l : d.val ≤ e.val)
    (a : H.model.Pin o A) : d.run a ∈ₕ U ↔ e.run a ∈ₕ U := by
  let k : Tick G := ⟨e.val-d.val,sub_nonneg.mpr l,by (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 := e.val - d.val
                                                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                      let q5 := Tropic.Step.one q4
                                                      let q6 := Scale.R.val (Scale.res G d.val)
                                                      let q7 := d.val - q6
                                                      have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 q7) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@mod G d))
                                                      let q10 := Tropic.Step.two q4
                                                      let q11 := Scale.R.val (Scale.res G e.val)
                                                      let q12 := e.val - q11
                                                      let q13 := Tropic.Op.sub q4 q6 q11
                                                      let q14 : (Tropic.Basis q4) := { base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q12) fun h => d.val))
                                                                                         (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => e.val) fun h => q13) (Tropic.fork q4 6 (fun h => q11) (Tropic.fork q4 7 (fun h => q6) fun h => q7))) }
                                                      have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 1 q2 17 rfl rfl) _ _ (Tropic.spot_intro q4 q14 3 d.val 17 rfl rfl) _ _ (Tropic.spot_intro q4 q14 4 e.val 17 rfl rfl)
                                                        (Tropic.Op.subRow q4 e.val d.val)
                                                      have q16 := Tropic.Lin.radd q4 q14 q13 (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q4 q14 5 q13 17 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 17 6))
                                                        (Tropic.spot_intro q4 q14 6 q11 17 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.spot_intro q4 q14 7 q6 17 rfl rfl) (Tropic.Op.subRow q4 q6 q11)
                                                      have q17 := Tropic.Lin.rzNeg q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 17 7)))) q16
                                                      have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q17
                                                      have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 2 q12 17 rfl rfl) _ _ (Tropic.spot_intro q4 q14 6 q11 17 rfl rfl) _ _ (Tropic.spot_intro q4 q14 4 e.val 17 rfl rfl)
                                                        (Tropic.Op.subRow q4 e.val q11)
                                                      have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 q7 _ (@Tropic.spot_intro q4 q14 8 q7 17 rfl rfl) q6 _
                                                        (Tropic.spot_intro q4 q14 7 q6 17 rfl rfl) _ _ (Tropic.spot_intro q4 q14 3 d.val 17 rfl rfl) (@Tropic.Op.subRow q4 _ q6))) _ q19
                                                      have q21 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q20)
                                                      have q22 := @Iff.mp _ (Tropic.Good q4 false false q13) (Tropic.Op.eqSub q4 q6 q11) (@Iff.mp _ _ (@RTrop.eq G _ _) h)
                                                      have q23 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q4 q14 5 q13 17 rfl rfl) q22
                                                      have q24 := Tropic.Lin.plus _ _ _ _ _ q21 (Tropic.Pack.spot (Nat.pow 17 5)) q23
                                                      have q38 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 q12) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@mod G e))
                                                      have q41 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 17 1)))))) 17 rfl rfl
                                                      have q43 := fun (q1 : ¬Scale.Mod G q2) => have q31 := (fun (q25 : Tropic.Cmp q4 q10 q2 q7) => have q26 := (Tropic.Step.cmp_link _ _ _ _ q25 (Tropic.Step.cmp_z q4
                                                        (Scale.v G) q2 q5 q1) :); have q27 := (Tropic.Mag.strong q4 q14 (Scale.v G) (Scale.v G) q7 (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.spot_intro q4 q14 8 q7 17 rfl rfl) q5
                                                        (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro q4 q14 0 q5 17 rfl rfl) q8 q26 :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 1 q2 17 rfl rfl) _ _
                                                        (Tropic.spot_intro q4 q14 8 q7 17 rfl rfl) q25 (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q29 := (Tropic.Mag.plus q4 q14 (Scale.v G)
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) q27 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 17 1)))) q28 :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 0 q5 17 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q2 17 rfl rfl) q1
                                                        (Tropic.Step.cmp_z _ _ _ _ q8) _ q29 (@Tropic.checked q4 q14 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q30 :) :); have q32 := (Tropic.Lin.ofSmall q4 q14 false q2 false q7
                                                        (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.spot_intro q4 q14 8 q7 17 rfl rfl) q31 :); have q36 := (fun (q9 : ¬Tropic.Cmp q4 q10 q2 q12) =>
                                                        have q33 := (Tropic.Lin.ofSmall q4 q14 false q2 true q12 (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.spot_intro q4 q14 2 q12 17 rfl rfl) q9 :);
                                                        have q34 := (Tropic.Lin.plus q4 q14 false q2 (Tropic.Pack.spot (Nat.pow 17 8)) q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) q33 :); (Tropic.Lin.finish q4 q14 false q2 true
                                                        (Tropic.Pack.spot (Nat.pow 17 1)) (@Tropic.spot_intro q4 _ 1 q2 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))) (Tropic.Pack.spot (Nat.pow 17 5)))
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q34) 0 (@Tropic.checked q4 q14 _ 17 rfl rfl)
                                                        (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :) :); have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :);
                                                        have q39 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q4 q14 2 q12 17 rfl rfl) _ _ (Tropic.spot_intro q4 q14 0 q5 17 rfl rfl) q38 q37 :);
                                                        have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 1 q2 17 rfl rfl) _ _ (Tropic.spot_intro q4 q14 2 q12 17 rfl rfl) (Classical.byContradiction q36)
                                                        (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 0 q5 17 rfl rfl) _ _
                                                        (Tropic.spot_intro q4 q14 1 q2 17 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q8) _ (Tropic.Mag.plus _ _ _ _ q39 _ q40) q41 :); (Tropic.Mag.finish _ _ q42 :)
                                                      exact Classical.byContradiction q43)⟩
  have t : G.Tiny k.val := by
    change G.Tiny (e.val-d.val)
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := e.val - d.val
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.two q5
     let q7 := Scale.R.val (Scale.res G e.val)
     let q8 := Tropic.Step.one q5
     let q9 := Scale.R.val (Scale.res G d.val)
     let q10 := Tropic.Op.sub q5 q9 q7
     let q11 := d.val - q9
     let q12 : (Tropic.Basis q5) := { base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => e.val - q7) fun h => q8) (Tropic.fork q5 2 (fun h => q2) fun h => d.val)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h =>
       e.val) fun h => q10) (Tropic.fork q5 6 (fun h => q7) (Tropic.fork q5 7 (fun h => q9) fun h => q11))) }
     have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 2 q2 17 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 d.val 17 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 e.val 17 rfl rfl) (Tropic.Op.subRow q5 e.val d.val)
     have q14 := Tropic.Lin.radd q5 q12 q10 (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q5 q12 5 q10 17 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.spot_intro q5 q12 6 q7 17 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 17 7))
       (Tropic.spot_intro q5 q12 7 q9 17 rfl rfl) (Tropic.Op.subRow q5 q9 q7)
     have q15 := Tropic.Lin.rzNeg q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))) q14
     have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q15
     have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 q11 _ (@Tropic.spot_intro q5 q12 8 q11 17 rfl rfl) q9 _ (Tropic.spot_intro q5 q12 7 q9 17 rfl rfl) _ _
       (Tropic.spot_intro q5 q12 3 d.val 17 rfl rfl) (@Tropic.Op.subRow q5 _ q9))) _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 0 _ 17 rfl rfl) q7 _ (Tropic.spot_intro q5 q12 6 q7 17 rfl rfl) _ _
       (Tropic.spot_intro q5 q12 4 e.val 17 rfl rfl) (@Tropic.Op.subRow q5 _ q7))
     have q18 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
     have q19 := @Iff.mp _ (Tropic.Good q5 false false q10) (Tropic.Op.eqSub q5 q9 q7) (@Iff.mp _ _ (@RTrop.eq G _ _) h)
     have q20 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q12 5 q10 17 rfl rfl) q19
     have q21 := Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.spot (Nat.pow 17 5)) q20
     have q25 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q8 q11) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@mod G d))
     have q29 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
     have q33 := Tropic.spot_intro q5 q12 0 (e.val - q7) 17 rfl rfl
     have q39 := fun (q1 : ¬Scale.Tiny G q2) => have q24 := (fun (q23 : ¬Tropic.Cmp q5 (Scale.v G) q8 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q23) :); have q26 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24)
       (Tropic.Step.cmp_z _ _ _ _ q25) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q5 q12 2 q2 17 rfl rfl) (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q25)
       (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q31 := (fun (q22 : Tropic.Cmp q5 q6 q2 q11) => have q28 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 2 q2 17 rfl rfl) _ _ (Tropic.spot_intro q5 q12 8 q11 17 rfl rfl) q22 q26
       (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 8 q11 17 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q8 17 rfl rfl) q25 (Tropic.Step.cmp_link _ _ _ _ q22 q26) _
       (Tropic.Mag.plus _ _ _ _ q27 _ q28) q29 :); (Tropic.Mag.finish _ _ q30 :) :); have q32 := (Tropic.Lin.ofSmall q5 q12 false q2 false q11 (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.spot_intro q5 q12 8 q11 17 rfl rfl) q31 :);
       have q36 := (fun (q3 : ¬Tropic.Cmp q5 q6 q2 (e.val - q7)) => have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 8)) q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))
       (Tropic.Lin.ofSmall _ _ false _ true _ _ q33 q3) :); (Tropic.Lin.finish q5 q12 false q2 true (Tropic.Pack.spot (Nat.pow 17 2)) (@Tropic.spot_intro q5 _ 2 q2 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 17 4)))))) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q34) 0
       (@Tropic.checked q5 q12 _ 17 rfl rfl) q26 :) :); have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q26 :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) _ _
       (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@mod G e))) q37 _ (@Tropic.Mag.plus q5 q12 _ _ q27 _ (@Tropic.Mag.weak q5 q12 _ q6 q2 _
       (Tropic.spot_intro q5 q12 2 q2 17 rfl rfl) _ _ q33 (Classical.byContradiction q36) q26 (Tropic.Mag.twoMark q5 (Scale.v G)))) (@Tropic.checked q5 q12 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q38 :)
     exact Classical.byContradiction q39)
  have eq : d+k=e := Subtype.ext (show d.val + (e.val-d.val) = _ by abel)
  rw [← eq,← run_run,k.tiny_run_mem U t]

section Congr
variable (h : G.res d.val = G.res e.val)
include h

/-- Zone membership depends on time only mod negligible (hence also `push` and `pull`). -/
theorem run_mem_congr (a : H.model.Pin o A) : d.run a ∈ₕ U ↔ e.run a ∈ₕ U := by
  rcases le_total d.val e.val with l|l
  · exact congr_le d e U h l a
  · exact (congr_le e d U h.symm l a).symm

theorem pull_congr : d.pull U V = e.pull U V := by
  ext; rw [mem_pull,mem_pull,d.run_mem_congr e V h]

theorem push_congr : d.push U = e.push U := by
  apply le_antisymm
  · intro o a m
    obtain ⟨b,k,rfl⟩ := (mem_push ..).mp m
    rw [d.run_mem_congr e _ h,mem_push]
    exact ⟨b,k,rfl⟩
  · intro o a m
    obtain ⟨b,k,rfl⟩ := (mem_push ..).mp m
    rw [e.run_mem_congr d _ h.symm,mem_push]
    exact ⟨b,k,rfl⟩
