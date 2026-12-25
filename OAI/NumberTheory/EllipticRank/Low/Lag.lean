-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Ticker

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Shoot

variable {r : Reel} {q : Cold r.C} (s : Shoot q) {a b : r.sig.Wire}

open Classical

def Rising (U : Film s.hall a) :=
  ∀ ⦃i j⦄, tick i ≤ tick j → U.frame i ≤ U.frame j

def lag (U : Film s.hall a) : Film s.hall a :=
  ⟨fun j => if tick j = 0 then ⊥ else U.still (prev j), by exact fun I => plot_fun fun J r_1 x a_1 => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto (fixed ℝ) J)) (Plot.app (legal_tick J) ‹Plot x›))
                                                             (legal_auto 0 J)) (Plot.app (Sub.legal_bot J) (Plot.app (Plot.app (Hall.legal_room (hall s) J) (legal_auto a J)) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Film.legal_still_fn J)
    (legal_auto a J)) (legal_auto U J)) (Plot.app (legal_prev J) ‹Plot x›))⟩

theorem still_lag (U : Film s.hall a) (j) :
    (s.lag U).still j = if tick j = 0 then ⊥ else U.still (prev j) := rfl

theorem frame_lag (U : Film s.hall a) (j) :
    (s.lag U).frame j = if tick j = 0 then (bay a).den else U.frame (prev j) := by
  rw [Film.frame,still_lag]
  split <;> rfl

variable {U : Film s.hall a}

theorem rise_lag (h : s.Rising U) : s.Rising (s.lag U) := by
  intro i j le
  rw [frame_lag,frame_lag]
  split
  · split; exact le_rfl
    exact U.lo _
  · rename_i hi
    have hj : tick j ≠ 0 := ne_of_gt ((lt_of_le_of_ne (bounds i).1 (Ne.symm hi)).trans_le le)
    rw [if_neg hj]
    apply h; linarith [tick_prev hi,tick_prev hj]

theorem delay (h : s.Rising U) : (s.lag U).Same s.meter U := by
  have e : (s.lag U).montage ⊆[s.meter.zoom ⊤] U.montage := by
    apply LeAt.of_le
    rw [← Sub.zone_le,Film.montage_zone,Film.montage_zone]
    refine Zone.pi_mono (hW := by exact fun I => plot_fun fun J r_1 x a_1 => legal_auto (core a) J) (hV := by exact fun I => Plot.app (Plot.app (Film.legal_frame I) (legal_auto a I)) (legal_auto U I)) ?_
    intro j; rw [frame_lag]
    split
    · exact U.lo _
    · rename_i w; apply h; linarith [tick_prev w]
  refine ⟨e,(Film.detect e _).mpr ?_⟩
  rw [vanish_top,sub_eq_zero]
  obtain ⟨k,w⟩ := s.lag_sum (f := fun j => (U.still j).dim)
    (g := fun j => ((s.lag U).still j).dim) (by exact fun I => plot_fun fun J r_1 x a_1 => Plot.app (Plot.app (Sub.legal_dim J) (Plot.app (Plot.app (Hall.legal_room (hall s) J) (legal_auto a J)) ‹Plot x›)) (Plot.app (Plot.app (Plot.app
      (Film.legal_still_fn J) (legal_auto a J)) (legal_auto U J)) ‹Plot x›)) (by exact fun I => plot_fun fun J r_1 x a_1 => Plot.app (Plot.app (Sub.legal_dim J) (Plot.app (Plot.app (Hall.legal_room (hall s) J) (legal_auto a J)) ‹Plot x›))
                                                                                   (Plot.app (Plot.app (Plot.app (Film.legal_still_fn J) (legal_auto a J)) (legal_auto (lag s U) J)) ‹Plot x›))
    (fun j => by rw [still_lag]; split; exact Sub.dim_bot; rfl)
  have sl := s.thin_slice ((s.bay_size a).of_le (U.still k).dim_nonneg (Sub.dim_mono le_top))
  rw [← add_zero ((s.lag U).len s.meter)]
  apply U.span_dim.eq ((s.lag U).span_dim.add sl)
  rw [Film.montage,Film.montage,Sub.dim_pi (hA := by exact fun I => Plot.app (Hall.legal_room (hall s) I) (legal_auto a I))
    (hU := by exact fun I => Plot.app (Plot.app (Film.legal_still_fn I) (legal_auto a I)) (legal_auto U I)) U.still,Sub.dim_pi (hA := by exact fun I => Plot.app (Hall.legal_room (hall s) I) (legal_auto a I))
    (hU := by exact fun I => Plot.app (Plot.app (Film.legal_still_fn I) (legal_auto a I)) (legal_auto (lag s U) I)) (s.lag U).still]
  exact w.symm

def spool : Spool s.hall where
  compiler := q.toCompiler
  budget := s.budget
  cap := s.start + 16 + 64 * (s.n : ℝˢ)
  pos := s.pos_budget
  capped j := by unfold budget; linarith [(bounds j).2]
  cap_nonneg := by
    have : 0 ≤ (s.n : ℝˢ) := by generalize s.n = n; (suffices qqq0 : ∀ (x8 : ℕ), @LE.le ℝ _ 0 (Nat.cast x8) from (by
                                                        set_option backward.isDefEq.respectTransparency false in
                                                        have qq13 := fun (qq1 : ShelfModel.Stage) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty qq1)
                                                          (@Transfer.tr_std qq1 ℝ 0) :); have qq11 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 n qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ qq2
                                                          (@Transfer.Prog.models_empty qq1) qq3 :); have qq6 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ qq5 :); have qq7 := (Transfer.Prog.models_push _
                                                          (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (qq2 i)) qq4 qq6 :); have qq8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq7 :);
                                                          have qq10 := (Transfer.finish _ _ qq8 (fun (qq9 : ShelfModel.Sample) => qqq0 (qq2 qq9)) :); (Transfer.doneBase qq1 _ qq10 :) :);
                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq11 :)
                                                        exact Transfer.doneClose _ _ qq13); clear n; intro n); positivity
    linarith [s.nonneg]
  wall := s.wall
  Script := s.Rising
  bot := by intro _ i j _; exact le_rfl
  top := by intro _ i j _; exact le_rfl
  image f h _ _ le := by
    rw [Film.frame_image,Film.frame_image]
    exact sup_le_sup (Zone.image_mono _ (h le)) le_rfl
  ker f h _ _ le := by
    rw [Film.frame_ker,Film.frame_ker]
    intro z x; simp only [Zone.mem_whereIn]
    exact fun k => ⟨h le k.1,k.2⟩
  prod h k _ _ le := by
    rw [Film.frame_prod,Film.frame_prod]
    intro z x w; have hx := Zone.mem_prod.mp w
    exact Zone.mem_prod.mpr ⟨h le hx.1,k le hx.2⟩
  pi hA hU h _ _ le := by
    rw [Film.frame_pi hA hU,Film.frame_pi hA hU]
    exact Zone.pi_mono (hW := by exact fun I => plot_fun fun J r_1 x a => Plot.app (legal_core J) (Plot.app (hA J) ‹Plot x›))
      (hV := by rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6; exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Film.legal_frame J) (Plot.app (hA J) ‹Plot x›)) (Plot.app (hU J) ‹Plot x›)) (legal_auto p4_6 J)) fun i => h i le
  lag := s.lag
  lag_script := s.rise_lag
  lag_rush b run _ g hg j hj := by
    obtain ⟨j,rfl⟩ := hj
    refine q.piece (fun k => tick (j k) = 0) (by (set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qqi1
                                                  have qq55 := fun (qq1 : ShelfModel.Stage) => have qq53 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 qqi1 qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                    (GermKit.U.standard (Type 3)) _ qqi1 _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq51 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 s.n qq4) =>
                                                    have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s.n _ qq4 (@Transfer.Prog.models_empty qq1) qq5 :); have qq8 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                    Fin ρ.2) _ _ qq7 :); have qq9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((hall s).J) _ (fun i => Fin (qq4 i)) qq6 qq8 :);
                                                    have qq10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq9 :); have qq49 := (fun (qq11 : Reidx qq1) (qq12 : (i : ShelfModel.Sample) → qq2 (qq11.run i) → Fin (qq4
                                                    (qq11.run i))) (qq13 : Rep qq11.stage j qq12) => have qq14 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qqi1 _ (fun i => qq2 (qq11.run i))
                                                    (@Transfer.Prog.models_empty qq11.stage) (Rep.reidx qq3 qq11) :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq14
                                                    (@Transfer.tr_std qq11.stage Type Prop) :); have qq16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq15 :); have qq43 := (fun (qq17 : NSA.Obj.El (Arr qqi1 (fixed Prop)))
                                                    (qq18 : Reidx qq11.stage) (qq19 : (i : ShelfModel.Sample) → qq2 (qq11.run (qq18.run i)) → Prop) (qq20 : Rep qq18.stage qq17 qq19) => have qq41 := (fun (qq21 : NSA.Obj.El qqi1)
                                                    (qq22 : Reidx qq18.stage) (qq23 : (i : ShelfModel.Sample) → qq2 (qq11.run (qq18.run (qq22.run i)))) (qq24 : Rep qq22.stage qq21 qq23) => have qq25 := (Rep.reidx (Rep.reidx
                                                    (Rep.reidx qq5 qq11) qq18) qq22 :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s.n _ (fun i => qq4 (qq11.run (qq18.run (qq22.run i))))
                                                    (@Transfer.Prog.models_empty qq22.stage) qq25 :); have qq27 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq11) qq18) qq22 :); have qq28 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                    (GermKit.U.standard (Type 3)) _ qqi1 _ (fun i => qq2 (qq11.run (qq18.run (qq22.run i)))) (@Transfer.Prog.models_empty qq22.stage) qq27 :); have qq29 := (Transfer.Prog.models_push _
                                                    (fun ρ => Type) (GermKit.U.standard Type) _ ((hall s).J) _ (fun i => Fin (qq4 (qq11.run (qq18.run (qq22.run i))))) qq28 (@Transfer.Prog.rep_readType _ _ _ _ _ qq26) :);
                                                    have qq30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr qqi1 (hall s).J) _ j _ (fun i => qq12 (qq18.run (qq22.run i))) qq29 (Rep.reidx (Rep.reidx qq13 qq18) qq22) :);
                                                    have qq31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qqi1 _ qq21 _ qq23 qq30 qq24 :); have qq32 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qqi1
                                                    ((hall s).J) j qq21) _ qq31 :); have qq33 := (@Transfer.Prog.models_push qq22.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin s.n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                    (fixed ℕ) Transfer.Prog.empty s.n) (ieval j qq21) (fun i => ⟨PUnit.unit, qq4 (qq11.run (qq18.run (qq22.run i)))⟩) (fun i => qq12 (qq18.run (qq22.run i)) (qq23 i)) qq26 qq32 :);
                                                    have qq34 := (Transfer.Prog.rep_read _ _ _ _ _ (@tick._proof_1 s.n (ieval j qq21)) _ qq33 :); have qq35 := (Transfer.tr_eq _ _ (tick (ieval j qq21)) _ _ _ qq34
                                                    (@Transfer.tr_std qq22.stage ℝ 0) :); have qq36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq28
                                                    (@Transfer.tr_std qq22.stage Type Prop) :); have qq37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr qqi1 (fixed Prop)) _ qq17 _ (fun i => qq19 (qq22.run i)) qq36
                                                    (Rep.reidx qq20 qq22) :); have qq38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qqi1 _ qq21 _ qq23 qq37 qq24 :); have qq39 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qqi1
                                                    (fixed Prop) qq17 qq21) _ qq38 :); (Transfer.tr_eq _ _ _ (ieval qq17 qq21) _ _ (Transfer.rep_truthData _ _ qq35) qq39 :) :); (Transfer.tr_all _ _ (fun i => truthData (tick
                                                    (ieval j i) = 0) = ieval qq17 i) (fun (i : ShelfModel.Sample) => fun (x38 : qq2 (qq11.run (qq18.run i))) => @Eq Prop (@Eq ℝ (Nat.cast (qq12 (qq18.run i) x38).val) 0) (qq19 i x38))
                                                    (Rep.reidx (Rep.reidx qq3 qq11) qq18) qq41 :) :); have qq44 := (Transfer.tr_ex (Arr qqi1 (fixed Prop)) _ (fun g => ∀ (i : NSA.Obj.El qqi1), truthData (tick (ieval j i) = 0) = ieval g i)
                                                    (fun (i : ShelfModel.Sample) => fun (x34 : qq2 (qq11.run i) → Prop) => ∀ (x35 : qq2 (qq11.run i)), @Eq Prop (@Eq ℝ (Nat.cast (qq12 i x35).val) 0) (x34 x35)) qq16 qq43 :); have qq47 := (fun
                                                    (qq45 : ShelfModel.Sample) => @AutoInt.solve (qq2 (qq11.run qq45)) Prop (fun (i : qq2 (qq11.run qq45)) => @Eq ℝ (Nat.cast (qq12 qq45 i).val) 0) :); (Transfer.doneBase qq11.stage _
                                                    (Transfer.finish _ _ qq44 qq47) :) :); (Transfer.discharge _ _ (Arr qqi1 (hall s).J) _ _ qq10 qq49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq51 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq53 :)
                                                  exact AutoInt.of_pred (AutoInt.of_spec (Transfer.doneClose _ _ qq55)))) ?_ ?_
      (b g hg _ (isInternal_arr j)) (run g hg (fun k => prev (j k)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                         rename_i qqi1
                                                                         let qq7 := (hall s).J
                                                                         let qq15 := Arr qqi1 qq7
                                                                         have qq54 := fun (qq1 : ShelfModel.Stage) => have qq52 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 qqi1 qq2) => have qq6 := (Transfer.Prog.models_push _
                                                                           (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qqi1 _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq50 := (fun (qq4 : ShelfModel.Sample → ℕ)
                                                                           (qq5 : Rep qq1 s.n qq4) => have qq8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s.n _ qq4 (@Transfer.Prog.models_empty qq1) qq5 :);
                                                                           have qq9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq8 :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq7 _
                                                                           (fun i => Fin (qq4 i)) qq6 qq9 :); have qq11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq10 :); have qq49 := (fun (qq12 : Reidx qq1)
                                                                           (qq13 : (i : ShelfModel.Sample) → qq2 (qq12.run i) → Fin (qq4 (qq12.run i))) (qq14 : Rep qq12.stage j qq13) => have qq16 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           Type 3) (GermKit.U.standard (Type 3)) _ qqi1 _ (fun i => qq2 (qq12.run i)) (@Transfer.Prog.models_empty qq12.stage) (Rep.reidx qq3 qq12) :);
                                                                           have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq7 _ (fun i => Fin (qq4 (qq12.run i))) qq16
                                                                           (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq12.stage)
                                                                           (@Rep.reidx qq1 _ _ s.n qq4 qq5 qq12))) :); have qq18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq17 :); have qq43 := (fun (qq19 : NSA.Obj.El qq15)
                                                                           (qq20 : Reidx qq12.stage) (qq21 : (i : ShelfModel.Sample) → qq2 (qq12.run (qq20.run i)) → Fin (qq4 (qq12.run (qq20.run i)))) (qq22 : Rep qq20.stage qq19 qq21) =>
                                                                           have qq41 := (fun (qq23 : NSA.Obj.El qqi1) (qq24 : Reidx qq20.stage) (qq25 : (i : ShelfModel.Sample) → qq2 (qq12.run (qq20.run (qq24.run i))))
                                                                           (qq26 : Rep qq24.stage qq23 qq25) => have qq27 := (Rep.reidx (Rep.reidx (Rep.reidx qq5 qq12) qq20) qq24 :); have qq28 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                           (fixed ℕ) _ s.n _ (fun i => qq4 (qq12.run (qq20.run (qq24.run i)))) (@Transfer.Prog.models_empty qq24.stage) qq27 :); have qq29 := (Rep.reidx (Rep.reidx
                                                                           (Rep.reidx qq3 qq12) qq20) qq24 :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ qqi1 _ (fun i => qq2 (qq12.run
                                                                           (qq20.run (qq24.run i)))) (@Transfer.Prog.models_empty qq24.stage) qq29 :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                           (GermKit.U.standard Type) _ qq7 _ (fun i => Fin (qq4 (qq12.run (qq20.run (qq24.run i))))) qq30 (@Transfer.Prog.rep_readType _ _ _ _ _ qq28) :);
                                                                           have qq32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq15 _ j _ (fun i => qq13 (qq20.run (qq24.run i))) qq31 (Rep.reidx (Rep.reidx qq14 qq20) qq24) :);
                                                                           have qq33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qqi1 _ qq23 _ qq25 qq32 qq26 :); have qq34 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                           (@ieval._proof_1 qqi1 qq7 j qq23) _ qq33 :); have qq35 := (@Transfer.Prog.models_push qq24.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin s.n)
                                                                           (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty s.n) (ieval j qq23) (fun i => ⟨PUnit.unit, qq4 (qq12.run (qq20.run (qq24.run i)))⟩)
                                                                           (fun i => qq13 (qq20.run (qq24.run i)) (qq25 i)) qq28 qq34 :); have qq36 := (Transfer.Prog.rep_read _ _ _ _ _ (@prev._proof_2 s.n (ieval j qq23)) _ qq35 :);
                                                                           have qq37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq15 _ qq19 _ (fun i => qq21 (qq24.run i)) qq31 (@Rep.reidx _ qq15 _ qq19 qq21 qq22 qq24) :);
                                                                           have qq38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qqi1 _ qq23 _ qq25 qq37 qq26 :); have qq39 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                           (@ieval._proof_1 qqi1 qq7 qq19 qq23) _ qq38 :); (Transfer.tr_eq _ _ (prev (ieval j qq23)) (ieval qq19 qq23) _ _ qq36 qq39 :) :); (Transfer.tr_all _ _ (fun i => prev
                                                                           (ieval j i) = ieval qq19 i) (fun i i_1 => ⟨if (qq13 (qq20.run i) i_1).val = 0 then qq4 (qq12.run (qq20.run i)) - 1 else (qq13
                                                                           (qq20.run i) i_1).val - 1, prev._proof_1 ⟨⟨PUnit.unit, qq4 (qq12.run (qq20.run i))⟩, qq13 (qq20.run i) i_1⟩⟩ = qq21 i i_1) (Rep.reidx
                                                                           (Rep.reidx qq3 qq12) qq20) qq41 :) :); have qq44 := (@Transfer.tr_ex qq12.stage qq15 (fun i => qq2 (qq12.run i) → Fin (qq4 (qq12.run i))) (fun g =>
                                                                           ∀ (i : NSA.Obj.El qqi1), prev (ieval j i) = ieval g i) (fun i g => ∀ (i_1 : qq2 (qq12.run i)), ⟨if (qq13 i i_1).val = 0 then qq4 (qq12.run i) - 1 else
                                                                           (qq13 i i_1).val - 1, prev._proof_1 ⟨⟨PUnit.unit, qq4 (qq12.run i)⟩, qq13 i i_1⟩⟩ = g i_1) qq18 qq43 :); have qq47 := (fun (qq45 : ShelfModel.Sample) =>
                                                                           @AutoInt.solve (qq2 (qq12.run qq45)) (Fin (qq4 (qq12.run qq45))) (fun i => ⟨if (qq13 qq45 i).val = 0 then qq4 (qq12.run qq45) - 1 else
                                                                           (qq13 qq45 i).val - 1, prev._proof_1 ⟨⟨PUnit.unit, qq4 (qq12.run qq45)⟩, qq13 qq45 i⟩⟩) :); (Transfer.doneBase qq12.stage _ (Transfer.finish _ _ qq44 qq47) :) :);
                                                                           (Transfer.discharge _ _ qq15 _ _ qq11 qq49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq50 :) :);
                                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq52 :)
                                                                         exact AutoInt.of_spec (Transfer.doneClose _ _ qq54))))
    · intro k h; rw [frame_lag,if_pos h]; exact ⟨rfl,le_rfl⟩

    · intro k h; rw [frame_lag,if_neg h]; refine ⟨rfl,?_⟩
      unfold budget; linarith [tick_prev h]

end Shoot
