-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Board
public import OAI.NumberTheory.EllipticRank.Flux.Approve
public import OAI.NumberTheory.RankCircuits.NSA.Step
public import OAI.NumberTheory.RankCircuits.NSA.RSumMore

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
open scoped OAI.NumberTheory.EllipticRank.FQ
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

variable {m : Mill z}

/-- Comparator sweep compatible with symmetries `s`.

  Entries indexed by rolls; each tick sorts matched pairs by meet/join.
  `braid g k` maps roll addresses as required when applying symmetry `g` at step `k`.
  Thus at `k=0` must realize left composition of symmetries. Requirements:
  braid carries a pair to a pair (in either order), and after tick,
  braid carries that pair to the same pair in order.

  By the end the braid must be the identity, forcing each entry to be symmetric
  in our use with small roll domain and legal trajectory from an orbit (`orbit`). -/
structure Sweep (X : m.C.Obj) where
  D : ℕˢ
  small : z.G.Mod D
  short : (D : ℝˢ) ≼ z.A
  s : z.Ω → (X ⟶ₕ X)
  spell : ∀ a, Spell (s a)
  inj : ∀ a, (s a).Injective
  low : ℕˢ → z.Ω → Prop
  mate : ℕˢ → z.Ω → z.Ω
  braid : z.Ω → ℕˢ → z.Ω → z.Ω
  mate_low {k} : k < D → ∀ a, low k (mate k a) ↔ ¬low k a
  inv {k} : k < D → ∀ a, mate k (mate k a) = a
  start g a : s (braid g 0 a) = (s g).comp (s a)
  done g a : braid g D a = a
  -- a pair of inputs rocks either straight or crossed
  shift g {k} : k < D → ∀ a, braid g (k+1) a = braid g k a ∨
    braid g (k+1) a = mate k (braid g k a)
  flips g {k} : k < D → ∀ a, braid g k (mate k a) = mate k (braid g k a)
  low_next g {k} : k < D → ∀ a, low k (braid g (k+1) a) ↔ low k a
  legal_s : Legal s
  legal_spell : Legal spell
  legal_low : Legal low
  legal_mate : Legal mate
  legal_braid : Legal braid

namespace Sweep

variable {X : m.C.Obj} (w : Sweep X)

theorem submod (U V N : X.Sub) :
    costOne N (U ⊓ V) + costOne N (U ⊔ V) ≤ costOne N U + costOne N V := by
  have h := U.travel_sort V N N
  rw [inf_idem,sup_idem] at h
  unfold costOne
  linarith [mul_le_mul_of_nonneg_left h m.lip_nonneg, charge_submod U V]

open Classical in
/-- One round of comparators. -/
def tick (k : ℕˢ) (a : z.Ω) (y : z.Ω → X.Sub) : X.Sub :=
  if w.low k a then y a ⊓ y (w.mate k a) else y a ⊔ y (w.mate k a)

open Classical in
theorem schematic : HX.Obj.Schematic (fun p => w.tick (ifst p) (isnd p)) :=
  .ite (.inf (.read (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (Input.Ω z)) J) ‹Plot x›))) (.read
    (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (w.legal_mate J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (Input.Ω z)) J) ‹Plot x›))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (Input.Ω z)) J) ‹Plot x›)))))
    (.sup (.read (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
       (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ))
       (Input.Ω z)) J) ‹Plot x›))) (.read (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (w.legal_mate J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1)
                                                (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (Input.Ω z)) J) ‹Plot x›))) (Transfer.Prog.plot_read
      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
      (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (Input.Ω z)) J) ‹Plot x›)))))
      (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (w.legal_low J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
            (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (Input.Ω z)) J) ‹Plot x›))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (Input.Ω z)) J) ‹Plot x›)))

theorem image_tick (g) (k : ℕˢ) (a) (y : z.Ω → X.Sub) :
    (w.s g).image (w.tick k a y) = w.tick k a (fun b => (w.s g).image (y b)) := by
  unfold tick
  split
  · rw [← Hom.image_inf_preimage,(w.inj g).preimage_image]
  · rw [Hom.image_sup]

/-- Reindex input array by braid, then sort = sort and reindex by next braid. -/
theorem braid_tick (g) {k} (hk : k < w.D) (a) (y : z.Ω → X.Sub) :
    w.tick k (w.braid g (k+1) a) y = w.tick k a (fun b => y (w.braid g k b)) := by
  classical
  simp only [tick,w.low_next g hk,w.flips g hk]
  rcases w.shift g hk a with h|h
  · rw [h]
  · rw [h,w.inv hk,inf_comm,sup_comm]

variable [z.G.Small z.Ω]

private theorem saving (v : ℕˢ → z.Ω → z.G.R)
    (step : ∀ k, k < w.D → ∀ a, w.low k a →
      v (k+1) a + v (k+1) (w.mate k a) ≤ v k a + v k (w.mate k a))
    (lv : Legal v) :
    z.meanRoll (v w.D) ≤ z.meanRoll (v 0) := by
  refine div_le_div_of_nonneg_right ?_ Quote.roll_pos.le
  apply Legal.descend (f := fun k => Scale.sum (v k)) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Scale.legal_sum J) (legal_auto (Input.Ω z) J)) (plot_proof fun i => ‹Scale.Small z.G (Input.Ω z)›)) (Plot.app
    (lv J) ‹Plot x›)) w.small
  intro k hk
  have e t : Scale.sum (fun a => v t a + v t (w.mate k a)) =
      Scale.sum (v t) + Scale.sum (v t) := by
    rw [Scale.sum_add (by exact fun I => Plot.app (lv I) (legal_auto t I)) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (lv J) (legal_auto t J)) (Plot.app (Plot.app (w.legal_mate J)
      (legal_auto k J)) ‹Plot x›)), Scale.sum_bij (w.mate k) (by exact fun I => Plot.app (w.legal_mate I) (legal_auto k I))
      (Function.Involutive.bijective (w.inv hk)) (g := v t) (by exact fun I => Plot.app (lv I) (legal_auto t I))
      (f := fun a => v t (w.mate k a)) (fun _ => rfl)]
  have dbl {x y : z.G.R} : x+x ≤ y+y → x ≤ y := by intro h; linarith
  apply dbl
  rw [←e,←e]
  apply Scale.sum_mono (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_add J) (Plot.app (Plot.app (lv J) (legal_auto (k + 1) J)) ‹Plot x›)) (Plot.app (Plot.app (lv J) (legal_auto (k + 1) J)) (Plot.app (Plot.app
    (w.legal_mate J) (legal_auto k J)) ‹Plot x›))) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_add J) (Plot.app (Plot.app (lv J) (legal_auto k J)) ‹Plot x›)) (Plot.app (Plot.app (lv J) (legal_auto k J))
    (Plot.app (Plot.app (w.legal_mate J) (legal_auto k J)) ‹Plot x›)))
  intro a
  by_cases l : w.low k a
  · exact step k hk a l
  simpa only [w.inv hk,add_comm] using step k hk _ ((w.mate_low hk a).mpr l)

theorem mean_strict {u v : z.Ω → z.G.R}
    (lu : Legal u) (lv : Legal v) (h : ∀ a, u a ≤ v a) (s : ∃ a, u a < v a) :
    z.meanRoll u < z.meanRoll v :=
  div_lt_div_of_pos_right (Scale.sum_lt lu lv h s) Quote.roll_pos

theorem mean_select (u : z.Ω → z.G.R) (lu : Legal u) :
    ∃ a, u a ≤ z.meanRoll u := by
  obtain ⟨a⟩ : Nonempty z.Ω := by (suffices q0 : ∀ (F : Frame), Nonempty F.roll.Ω from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q10 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2
                                        (q4.run i)) => have q6 := (Transfer.tr_nonempty (Input.Ω z) _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
                                        (@Rep.reidx q1 _ _ z.f q2 q3 q4))) :); have q8 := (fun (q7 : ShelfModel.Sample) => q0 (q2 (q4.run q7)) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q6 q8) :) :);
                                        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q12 :)
                                      exact Transfer.doneClose _ _ q14); intro F); infer_instance
  by_contra! h
  exact lt_irrefl _ ((meanRoll_const _).symm.trans_lt
    (mean_strict (by exact fun I => plot_fun fun J r x a => legal_auto (Input.meanRoll z u) J) lu (fun i => (h i).le) ⟨a,h a⟩))

def Fixed (U : X.Sub) : Prop := ∀ g, (w.s g).image U = U

/-- Rolling noise: pull back through each symmetry. -/
def pull (N : X.Sub) (a) := (w.s a).preimage N

omit [z.G.Small z.Ω] in
theorem legal_pull : Legal w.pull := by unfold pull; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J_1) (legal_auto X J_1)) (legal_auto X J_1)) (Plot.app
                                          (w.legal_s J_1) ‹Plot x_1›)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))

theorem cost_pull (hb : Bare X) (U N : X.Sub) :
    cost (w.pull N) U = z.meanRoll (fun a => costOne N ((w.s a).image U)) := by
  unfold cost
  rw [← meanRoll_const (charge m U), ← meanRoll_mul _ (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Obj.Sub.legal_travel J) (legal_auto X J)) (legal_auto U J)) (Plot.app (Plot.app (legal_pull w J)
    (legal_auto N J)) ‹Plot x›)),
    ← meanRoll_add (by exact fun I => plot_fun fun J r x a => legal_auto (charge m U) J) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_mul J) (legal_auto m.lip J)) (Plot.app (Plot.app (Plot.app
      (Obj.Sub.legal_travel J) (legal_auto X J)) (legal_auto U J)) (Plot.app (Plot.app (legal_pull w J) (legal_auto N J)) ‹Plot x›)))]
  congr 1
  funext a
  rw [pull,← (w.inj a).travel_image,((w.inj a).bijective le_rfl).2.image_preimage,costOne]
  have c := Clean.spell (w.spell a) hb hb
  rw [le_antisymm (c.charge_image_le U) (by
    simpa only [(w.inj a).preimage_image] using c.charge_preimage_le ((w.s a).image U))]

/-- From cost against rolling noise (average cost of orbit against `N`)
  get a symmetric witness against `N` with at most that cost.
  Sweep the orbit via Mill iteration; telescope cost and symmetry discrepancy. -/
theorem orbit (hb : Bare X) (U N : X.Sub) :
    ∃ V : X.Sub, w.Fixed V ∧ costOne N V ≤ cost (w.pull N) U := by
  classical
  obtain ⟨y,ly,first,next⟩ := m.idc X w.D w.short (x := fun a => (w.s a).image U)
    (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto X J)) (legal_auto X J)) (Plot.app (w.legal_s J) ‹Plot x›)) (legal_auto U J)) (f := w.tick) w.schematic
  obtain ⟨a,ha⟩ := mean_select (lu := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_costOne J) (legal_auto X J)) (legal_auto N J)) (Plot.app (Plot.app (ly J) (legal_auto w.D J)) ‹Plot x›)) (fun a => costOne N
    (y w.D a))
  refine ⟨y w.D a, fun g => ?_,ha.trans ?_⟩
  · have h := w.saving (lv := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Obj.Sub.legal_travel J_1) (legal_auto X J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_1)
                                   (legal_auto X J_1)) (legal_auto X J_1)) (legal_auto (w.s g) J_1)) (Plot.app (Plot.app (ly J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)))
                                   (Plot.app (Plot.app (ly J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (Plot.app (w.legal_braid J_1) (legal_auto g J_1)) (Plot.app
      (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))) (fun k a => ((w.s g).image (y k a)).travel (y k (w.braid g k a)))
      (fun k hk b l => by
        simp only [next k hk,w.braid_tick g hk,w.image_tick]
        rw [tick,tick,tick,tick]
        simp only [l, w.mate_low hk, w.inv hk, if_true, not_true_eq_false, if_false]
        rw [sup_comm,sup_comm (y k _)]
        exact HX.Obj.Sub.travel_sort ..)
    simp only [w.done, first, w.start, Hom.image_comp, HX.Obj.Sub.travel_self] at h
    rw [← HX.Obj.Sub.travel_zero]
    by_contra e
    exact not_lt_of_ge h (mean_strict (by exact fun I => plot_fun fun J r x a => legal_auto 0 J)
      (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Obj.Sub.legal_travel J) (legal_auto X J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto X J)) (legal_auto X J)) (legal_auto (w.s g) J))
            (Plot.app (Plot.app (ly J) (legal_auto w.D J)) ‹Plot x›))) (Plot.app (Plot.app (ly J) (legal_auto w.D J)) ‹Plot x›))
      (fun _ => HX.Obj.Sub.travel_nonneg ..)
      ⟨a,(HX.Obj.Sub.travel_nonneg ..).lt_of_ne (Ne.symm e)⟩)
  · simp only [w.cost_pull hb,← congrFun first]
    apply w.saving (fun k a => costOne N (y k a)) (lv := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => (Plot.app (Plot.app (Plot.app (legal_costOne J_1) (legal_auto X J_1) :) (legal_auto N J_1) :) (Plot.app
      (Plot.app (ly J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :) :) a_1 :) :))
    intro k hk b l
    simp [next k hk,tick,l,w.mate_low hk,w.inv hk]
    rw [sup_comm]
    exact submod ..

omit [z.G.Small z.Ω] in
/-- Get layout quotation if layout cuts are exactly symmetric cuts.
  Use Cash quote for rolling noise; symmetric challengers see unchanged cost,
  winner becomes symmetric via `orbit`. -/
theorem board {α : Type*} {r : Pool z} {a : Mold m α} (w : Sweep a.carrier)
    (hb : Bare a.carrier) (c : Canvas r a.carrier) (fix : ∀ x, w.Fixed (a.cut x))
    (onto : ∀ U, w.Fixed U → ∃ x, a.cut x = U) :
    Board r a := by
  intro T N d lN ld
  have := r.small
  let k (t) (g) : Shade r (w.pull (N t) g) := (d t).preimage (w.spell g) c.1
  have lk : Legal k := by unfold k; exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Shade.legal_preimage J_1) (legal_auto a.carrier J_1))
                            (legal_auto a.carrier J_1)) (Plot.app (lN J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))) (Plot.app (w.legal_s J_1) ‹Plot x_1›)) (Plot.app (ld J_1) (Plot.app
                            (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))) (Plot.app (w.legal_spell J_1) ‹Plot x_1›)) (legal_auto c.1 J_1)
  refine ⟨fun t => approval (hd := by exact fun I => Plot.app (lk I) (legal_auto t I)) (k t), ?_, fun t => ⟨fun x => ?_, ?_⟩⟩
  · unfold approval
    exact fun I =>
            plot_fun fun J r_1 x a_1 =>
              Plot.app
                (Plot.app (Plot.app (legal_noise m J) (legal_auto a.carrier.wire J))
                  (plot_fun fun J_1 r_2 x_1 a_2 =>
                    plot_val
                      (Plot.app
                        (Plot.app (lk J_1)
                          (Plot.app (Plot.asLegal ‹Plot x› J_1)
                            (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))
                        ‹Plot x_1›)))
                (plot_proof fun i =>
                  approval._proof_1 (k (x i)) fun I => Plot.app (lk I) (legal_auto (x i) I))
  · simpa only [w.cost_pull hb,fix x _,meanRoll_const] using (approved (hN := by exact fun I => Plot.app (legal_pull w I) (legal_auto (N t) I)) (hd := by exact fun I => Plot.app (lk I) (legal_auto t I)) (k t) hb).upper (a.cut x)
  · obtain ⟨U,hU⟩ := (approved (hN := by exact fun I => Plot.app (legal_pull w I) (legal_auto (N t) I)) (hd := by exact fun I => Plot.app (lk I) (legal_auto t I)) (k t) hb).lower
    obtain ⟨V,f,h⟩ := w.orbit hb U (N t)
    obtain ⟨x,rfl⟩ := onto V f
    exact ⟨x,h.trans hU⟩
