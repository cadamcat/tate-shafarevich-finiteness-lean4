-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.Hop
public import OAI.NumberTheory.EllipticRank.Engine.ModelAPI

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

abbrev Tick (G : Scale) := {d : ℝˢ // 0 ≤ d ∧ G.Mod d}

namespace Tick

theorem nonneg (d : Tick G) : 0 ≤ d.val := d.property.1
theorem mod (d : Tick G) : G.Mod d.val := d.property.2
theorem neg_mod (d : Tick G) : G.Mod (-d.val) := by (set_option backward.isDefEq.respectTransparency false in
                                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                     let q5 := Tropic.Step.one q4
                                                     have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                     have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => -d.val) (Tropic.fork q4 2 (fun h => d.val) fun h =>
                                                       Tropic.Step.zero q4) }) 1 (-d.val) 7 rfl rfl
                                                     have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => -d.val) (Tropic.fork q4 2 (fun h => d.val) fun h =>
                                                       Tropic.Step.zero q4) }) 2 d.val 7 rfl rfl
                                                     have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => -d.val) (Tropic.fork q4 2 (fun h => d.val) fun h =>
                                                       Tropic.Step.zero q4) }) 3 (Tropic.Step.zero q4) 7 rfl rfl
                                                     have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.negRow q4 d.val)
                                                     have q13 := Tropic.Lin.ofZero _ _ false (-d.val) _ (Tropic.Lin.rzNeg _ _ _ q12)
                                                     have q14 := Tropic.Lin.ofGood _ _ false (-d.val) true _ _ q11 rfl
                                                     have q19 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => -d.val) (Tropic.fork q4 2 (fun h => d.val) fun h =>
                                                       Tropic.Step.zero q4) }) 0 q5 7 rfl rfl
                                                     have q22 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => -d.val) (Tropic.fork q4 2 (fun h => d.val) fun h => Tropic.Step.zero q4) })
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                     have q24 := fun (q1 : ¬Scale.Mod G (-d.val)) => have q17 := (fun (q8 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) (-d.val) d.val) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 7 3))) q14 (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q10 q8) :); (Tropic.Lin.finish _ _ _ _ true _
                                                       (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q13 _ q15) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q4 (Scale.v G) (-d.val) q5 q1) :) :);
                                                       have q18 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q17) (Tropic.Step.cmp_z q4 (Scale.v G) (-d.val) q5 q1) :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q19
                                                       (@mod G d) q18 (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q21 := (Tropic.Mag.plus _ _ _ _ q20 _ (@Tropic.Mag.weak q4 _ _ _ _ _ q9 _ _ q10 (Classical.byContradiction q17)
                                                       (Tropic.Step.cmp_z q4 (Scale.v G) (-d.val) q5 q1) (@Tropic.Mag.twoMark q4 _)) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q9 q1 q7 _ q21 q22 :);
                                                       (Tropic.Mag.finish _ _ q23 :)
                                                     exact Classical.byContradiction q24)

instance : Zero (Tick G) := ⟨⟨0,le_rfl,by (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                           have q5 := fun (q1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q3 (Scale.v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 (@Eq.refl (Hy ℝ) (Tropic.Step.zero q3))
                                           exact Classical.byContradiction q5)⟩⟩
instance : Add (Tick G) :=
  ⟨fun d e => ⟨d.val+e.val,add_nonneg d.nonneg e.nonneg,by (set_option backward.isDefEq.respectTransparency false in
                                                            let q2 := d.val + e.val
                                                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                            let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                            let q6 := Tropic.Step.one q5
                                                            have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                            let q10 := Tropic.Step.two q5
                                                            have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => e.val) fun h =>
                                                              d.val) }) 3 d.val 7 rfl rfl
                                                            have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => e.val) fun h =>
                                                              d.val) }) 2 e.val 7 rfl rfl
                                                            have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => e.val) fun h =>
                                                              d.val) }) 1 q2 7 rfl rfl
                                                            have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (@Eq.refl (Hy ℝ) q2)
                                                            have q15 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                            have q24 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => e.val) fun h =>
                                                              d.val) }) 0 q6 7 rfl rfl
                                                            have q27 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => e.val) fun h => d.val) })
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                              (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 7 1)))))) 7 rfl rfl
                                                            have q29 := fun (q1 : ¬Scale.Mod G q2) => have q19 := (fun (q16 : Tropic.Cmp q5 q10 q2 d.val) => have q17 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ _ _ _ _ q11 q6 _
                                                              (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) (@mod G d) (@Tropic.Step.cmp_link q5 q10 q2 _ q16 (@Tropic.Step.cmp_z q5 _ q2 q6 q1)) (@Tropic.Mag.rootMark q5 _)) _
                                                              (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 _ _ q11 q16 (@Tropic.Step.cmp_z q5 _ q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                              (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) _ _ q13 q1 q8 _ q17 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q18 :) :); have q22 := (fun
                                                              (q9 : ¬Tropic.Cmp q5 q10 q2 e.val) => have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q19) (Tropic.Pack.spot
                                                              (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q9) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _
                                                              (Tropic.Lin.plus _ _ _ _ _ q15 _ q20) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :); have q23 := (Tropic.Step.cmp_link _ _ _ _
                                                              (Classical.byContradiction q22) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q24 (@mod G e) q23 (Tropic.Mag.rootMark q5
                                                              (Scale.v G)) :); have q26 := (Tropic.Mag.plus _ _ _ _ q25 _ (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 _ _ q12 (Classical.byContradiction q22) (Tropic.Step.cmp_z q5
                                                              (Scale.v G) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q13 q1 q8 _ q26 q27 :); (Tropic.Mag.finish _ _ q28 :)
                                                            exact Classical.byContradiction q29)⟩⟩

@[simp] theorem val_zero : (0 : Tick G).val = 0 := rfl
@[simp] theorem val_add (d e : Tick G) : (d+e).val = d.val + e.val := rfl

/-- Action on points by ticking representatives. `run_pin`: works since eye test
at nonnegative offset knows eye test at zero. -/
def run (d : Tick G) (a : H.model.Pin o A) :=
  H.pin o (hop d.val ⋆ₑ (H.rep_pin a).choose)

variable (d e : Tick G) (a c : H.model.Pin o A)

theorem run_pin {x : H.Signal A} (h : H.Live o x) :
    d.run (H.pin o x) = H.pin o (hop d.val ⋆ₑ x) := by
  obtain ⟨m,k⟩ := (H.rep_pin (H.pin o x)).choose_spec
  rw [run,(m.hop d.mod).pin_eq (h.hop d.mod),← Op.act_sub]
  have z := ((m.pin_eq h).mp k).tick d.mod
  rw [Guard.tick_see,zero_add] at z
  exact z.earlier (by (set_option backward.isDefEq.respectTransparency false in
                       have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                       have q4 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                       have q6 := fun (q1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q3 (Scale.v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                       exact Classical.byContradiction q6)) d.nonneg

theorem legal_run : Legal (@run _ _ _ _ H o) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → K.Wire), Plot x → ∀ (x_1 : Obj.El ↑I → Tick G), Plot x_1 → ∀ (x_2 : (i : Obj.El ↑I) → (model H).Pin o (x i)), Plot x_2 → Plot fun i => run (x_1 i) (x_2 i) from fun I => plot_fun fun J r x a =>
    plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I A hA d hd a ha => (?_ : Plot fun i => run (d i) (a i))
  obtain ⟨x,_,h,rfl⟩ := H.present_pin ha.asLegal
  simp only [fun i => (d i).run_pin (h i),plot_iff_legal]
  exact H.legal_pin (l := by exact fun I_1 => plot_fun fun J r x_1 a => Transfer.Prog.plot_read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Op ρ.1.2) × Alphabet.Expr ρ.1.1.2 ρ.1.2) (fun ρ =>
                               Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ => (ρ.1.2 ρ.1.1.2) ρ.2) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Op ρ.1.2) (fun ρ => Alphabet.Expr ρ.1.1.2 ρ.1.2)
    (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Op ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ =>
    Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J) (Plot.app (H.legal_port J) (Plot.app (Plot.asLegal hA J) ‹Plot x_1›))) (Transfer.Prog.plot_read ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) (fun ρ =>
    Alphabet.Op ρ.1.1.2) (fun ρ => Alphabet.post ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => ℝ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2)
    (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Alphabet.Socket ρ.1.2) (fun ρ => Alphabet.tick ρ.2)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J) (plot_val (Plot.app (Plot.asLegal hd J) ‹Plot x_1›)))))
    (plot_val (Plot.app (Plot.asLegal hd J) ‹Plot x_1›))))) (Plot.app (‹Legal x› J) ‹Plot x_1›))) (fun i => (h i).hop (d i).mod)

@[simp] theorem zero_run : (0 : Tick G).run a = a := by
  obtain ⟨x,h,rfl⟩ := H.rep_pin a; simp [run_pin _ h]

theorem run_run : e.run (d.run a) = (d+e).run a := by
  obtain ⟨x,h,rfl⟩ := H.rep_pin a; rw [d.run_pin h,e.run_pin (h.hop d.mod), run_pin _ h]
  rw [← Op.mul_act,hop_hop,val_add,add_comm d.val]

@[simp] theorem run_add : d.run (a+c) = d.run a + d.run c := by
  obtain ⟨x,h,rfl⟩ := H.rep_pin a; obtain ⟨y,k,rfl⟩ := H.rep_pin c
  rw [← h.pin_add k,d.run_pin (h.add k),d.run_pin h,d.run_pin k,
    Op.act_add,(h.hop d.mod).pin_add (k.hop d.mod)]

@[simp] theorem run_zero : d.run (0 : H.model.Pin o A) = 0 := by
  simpa using d.run_add (0 : H.model.Pin o A) 0

@[simp] theorem run_sub : d.run (a-c) = d.run a - d.run c := by
  rw [eq_sub_iff_add_eq,← run_add,sub_add_cancel]

theorem act_run (f : K.Arr A B) : H.model.act f (d.run a) = d.run (H.model.act f a) := by
  obtain ⟨x,h,rfl⟩ := H.rep_pin a
  rw [d.run_pin h,h.act_pin,d.run_pin (h.send f),(h.hop d.mod).act_pin,hop_send]

/-- A solution transports to a delayed solution. -/
theorem transport {E : H.Ticket A} {i} (w : H.Ready o i)
    (g : H.Silent o (plug i ▷ E.g)) :
    H.Plays o (hop d.val * plug i) ∧
    H.Silent o ((hop d.val * plug i) ▷ E.g) ∧
    d.run (H.pin o (plug i ⋆ₑ E.x)) = H.pin o ((hop d.val * plug i) ⋆ₑ E.x) := by
  have p : H.Plays o (hop d.val * plug i) := by
    rw [hop,post_after_plug]
    exact (w.tick d.mod).post d.mod d.nonneg
  have hh : H.Silent o (((hop d.val * plug i) ▷ E.g).shift d.val) := by
    rw [Op.mul_load]; exact g.tick d.mod
  exact ⟨p,hh.trans (.unshift (p.stable.load E.ok) d.mod d.nonneg),
    by rw [Op.mul_act,d.run_pin (w.plays.live E.good)]⟩

/-- Maps each zone into itself. -/
theorem run_mem (U : H.model.Zone A) {a : H.model.Pin o A} (h : a ∈ₕ U) :
    d.run a ∈ₕ U := by
  obtain ⟨E,rfl⟩ := H.rep_zone U
  obtain ⟨i,w,g,rfl⟩ := H.mem_zone.mp h
  obtain ⟨p,z,k⟩ := d.transport (E := E) w g
  rw [k]; exact H.plays_zone E p z
