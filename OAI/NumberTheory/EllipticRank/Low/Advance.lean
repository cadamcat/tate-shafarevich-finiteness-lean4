-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Gauge
public import OAI.NumberTheory.EllipticRank.Low.Sleet

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

variable {r : Reel} (q : Cold r.C) {a : r.K.Wire}

def Cold.stamp (n : ℕ) := q.A * (n : ℝˢ)

theorem Cold.future {I : NSA.Obj} (f : I → r.C.Zone a) (hf : Legal f) :
    ∀ᶠ n in Filter.atTop, ∀ i, Quick (r := r) q.toCompiler (q.stamp n) (f i) := by
  suffices h : ∃ n, ∀ i, Quick (r := r) q.toCompiler (q.stamp n) (f i) by
    obtain ⟨n,k⟩ := h
    refine Filter.eventually_atTop.mpr ⟨n,fun m hm i => q.mono (k i) (fun _ => ?_)⟩
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm) q.pos.le
  by_contra! bad
  choose v hv using bad
  obtain ⟨g,hg⟩ := extend_seq v
  obtain ⟨P,r',u,e⟩ := Testable.exists_retract (A := HFin horizonN)
  obtain ⟨n,w⟩ := q.supply (Z := fun p => f (g (hval (r' p)))) (by exact fun I => plot_fun fun J r_1 x a_1 => legal_auto a J) (by exact fun I_1 => plot_fun fun J r_1 x a_1 => Plot.app (hf J) (Plot.app (legal_ieval_const g J)
    (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
    (fixed ℕ) Transfer.Prog.empty horizonN) J) (Plot.app (legal_ieval_const r' J) a_1)))))
  obtain ⟨j,hj⟩ : ∃ j : HFin horizonN, hval j = std n := by
    have h := horizonN_gt n
    (suffices qqq0 : ∀ (capture : ℕ), n < capture → ∃ (j : Fin capture), j.val = n from (by
        set_option backward.isDefEq.respectTransparency false in
        have qq25 := fun (qq1 : ShelfModel.Stage) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std n) _ (fun i => n) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 ℕ n) :); have qq23 := (fun
          (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 horizonN qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ qq2 qq4 qq3 :); have qq6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq5 :);
          have qq22 := (fun (qq7 : Reidx qq1) (qq8 : ∀ (i : ShelfModel.Sample), n < qq2 (qq7.run i)) => have qq17 := (fun (qq9 : NSA.Obj.El (HFin horizonN)) (qq10 : Reidx qq7.stage) (qq11 : (i : ShelfModel.Sample) → Fin (qq2 (qq7.run
          (qq10.run i)))) (qq12 : Rep qq10.stage qq9 qq11) => have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ (fun i => qq2 (qq7.run (qq10.run i))) (@Transfer.Prog.models_empty qq10.stage) (Rep.reidx
          (Rep.reidx qq3 qq7) qq10) :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin horizonN) _ qq9 _ qq11 qq13 qq12 :); have qq15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 horizonN qq9) _ qq14 :);
          (Transfer.tr_eq _ _ (hval qq9) _ _ _ qq15 (@Transfer.tr_std qq10.stage ℕ n) :) :); have qq18 := (Transfer.tr_ex (HFin horizonN) _ (fun j => hval j = std n) (fun i j => j.val = n) (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx qq1 _ _ _ qq2 qq3 qq7))) qq17 :); have qq20 := (fun (qq19 : ShelfModel.Sample) => qqq0 _ (qq8 qq19) :);
          (Transfer.doneBase qq7.stage _ (Transfer.finish _ _ qq18 qq20) :) :); (Transfer.dischargeProof _ _ _ h _ qq6 qq22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq23 :)
        exact Transfer.doneClose _ _ qq25); clear h; intro capture h)
    exact ⟨⟨n,h⟩,rfl⟩
  apply hv n
  rw [← hg,← hj,← e j]
  exact w.pull (hg := by (set_option backward.isDefEq.respectTransparency false in
               let qq6 := HFin horizonN
               let qq22 := Arr Probe.solo.obj P.obj
               have qq61 := fun (qq1 : ShelfModel.Stage) => have qq59 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 P.obj qq2) => have qq57 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 horizonN qq4) =>
                 have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ qq4 (@Transfer.Prog.models_empty qq1) qq5 :); have qq8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq7 :);
                 have qq9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq6 _ (fun i => Fin (qq4 i)) (@Transfer.Prog.models_empty qq1) qq8 :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                 (GermKit.U.standard (Type 3)) _ P.obj _ qq2 qq9 qq3 :); have qq11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq10 :); have qq55 := (fun (qq12 : Reidx qq1) (qq13 : (i : ShelfModel.Sample) → Fin (qq4
                 (qq12.run i)) → qq2 (qq12.run i)) (qq14 : Rep qq12.stage u qq13) => have qq53 := (fun (qq15 : Reidx qq12.stage) (qq16 : (i : ShelfModel.Sample) → Fin (qq4 (qq12.run (qq15.run i)))) (qq17 : Rep qq15.stage j qq16) =>
                 have qq18 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ Probe.solo.obj _ (fun i => PUnit.{4}) (@Transfer.Prog.models_empty qq15.stage) (@Transfer.tr_std qq15.stage (Type 3)
                 (PUnit.{4})) :); have qq19 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => qq2 (qq12.run (qq15.run i))) qq18 (Rep.reidx (Rep.reidx qq3 qq12) qq15) :);
                 have qq20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq19 :); have qq47 := (fun (qq21 : NSA.Obj.El qq22) (qq23 : Reidx qq15.stage) (qq24 : (i : ShelfModel.Sample) → PUnit.{4} → qq2 (qq12.run (qq15.run
                 (qq23.run i)))) (qq25 : Rep qq23.stage qq21 qq24) => have qq30 := (Rep.reidx (Rep.reidx (Rep.reidx qq5 qq12) qq15) qq23 :); have qq34 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq12) qq15) qq23 :); have qq45 := (fun
                 (qq26 : NSA.Obj.El Probe.solo.obj) (qq27 : Reidx qq23.stage) (qq28 : ShelfModel.Sample → PUnit.{4}) (qq29 : Rep qq27.stage qq26 qq28) => have qq31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _
                 (fun i => qq4 (qq12.run (qq15.run (qq23.run (qq27.run i))))) (@Transfer.Prog.models_empty qq27.stage) (Rep.reidx qq30 qq27) :); have qq32 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq31 :);
                 have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq6 _ (fun i => Fin (qq4 (qq12.run (qq15.run (qq23.run (qq27.run i)))))) (@Transfer.Prog.models_empty qq27.stage) qq32 :);
                 have qq35 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => qq2 (qq12.run (qq15.run (qq23.run (qq27.run i))))) qq33 (Rep.reidx qq34 qq27) :);
                 have qq36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr qq6 P.obj) _ u _ (fun i => qq13 (qq15.run (qq23.run (qq27.run i)))) qq35 (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u _
                 (@Rep.reidx _ _ _ u qq13 qq14 qq15) qq23) qq27) :); have qq37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq6 _ j _ (fun i => qq16 (qq23.run (qq27.run i))) qq36 (@Rep.reidx _ qq6 _ j _
                 (@Rep.reidx _ qq6 _ j qq16 qq17 qq23) qq27) :); have qq38 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq6 P.obj u j) _ qq37 :); have qq39 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                 (Type 3)) _ Probe.solo.obj _ (fun i => PUnit.{4}) (@Transfer.Prog.models_empty qq27.stage) (@Transfer.tr_std qq27.stage (Type 3) (PUnit.{4})) :); have qq40 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                 (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => qq2 (qq12.run (qq15.run (qq23.run (qq27.run i))))) qq39 (Rep.reidx qq34 qq27) :); have qq41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq22 _ qq21 _ (fun i =>
                 qq24 (qq27.run i)) qq40 (Rep.reidx qq25 qq27) :); have qq42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Probe.solo.obj _ qq26 _ qq28 qq41 qq29 :); have qq43 := (Transfer.Prog.rep_read _ _ _ _ _
                 (@ieval._proof_1 Probe.solo.obj P.obj qq21 qq26) _ qq42 :); (Transfer.tr_eq _ _ (ieval u j) (ieval qq21 qq26) _ _ qq38 qq43 :) :); (@Transfer.tr_all qq23.stage Probe.solo.obj (fun i => PUnit.{4}) (fun i =>
                 ieval u j = ieval qq21 i) (fun i i_1 => qq13 (qq15.run (qq23.run i)) (qq16 (qq23.run i)) = qq24 i i_1) (@Transfer.tr_std qq23.stage (Type 3) (PUnit.{4})) qq45 :) :); have qq48 := (@Transfer.tr_ex qq15.stage qq22 (fun i =>
                 PUnit.{4} → qq2 (qq12.run (qq15.run i))) (fun g => ∀ (i : NSA.Obj.El Probe.solo.obj), ieval u j = ieval g i) (fun i g => ∀ (i_1 : PUnit.{4}), qq13 (qq15.run i) (qq16 i) = g i_1) qq20 qq47 :); have qq51 := (fun
                 (qq49 : ShelfModel.Sample) => @AutoInt.solve (PUnit.{4}) (qq2 (qq12.run (qq15.run qq49))) (fun i => qq13 (qq15.run qq49) (qq16 qq49)) :); (Transfer.doneBase qq15.stage _ (Transfer.finish _ _ qq48 qq51) :) :);
                 (Transfer.discharge _ _ qq6 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx qq1 _ _ _ qq4 qq5 qq12))) qq53 :) :);
                 (Transfer.discharge _ _ (Arr qq6 P.obj) _ _ qq11 qq55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq59 :)
               exact AutoInt.of_spec (Transfer.doneClose _ _ qq61))) (fun _ => u j)

namespace Cold

theorem single (U : r.C.Zone a) :
    ∀ᶠ n in Filter.atTop, Quick (r := r) q.toCompiler (q.stamp n) U :=
  (q.future (hf := by exact fun I => plot_fun fun J r_1 x a_1 => legal_auto U J) (fun _ : Probe.solo => U)).mono fun _ h => h (std PUnit.unit)

theorem future2 {I J : NSA.Obj.{0}}
    (f : I → J → r.C.Zone a) (hf : Legal f) :
    ∀ᶠ n in Filter.atTop, ∀ i j, Quick (r := r) q.toCompiler (q.stamp n) (f i j) :=
  (q.future (hf := by exact fun I_1 => plot_fun fun J_1 r_1 x a_1 => Plot.app (Plot.app (hf J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
                        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                        (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_1) a_1))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
     ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
     (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_1) a_1))) (fun x : I ×ᵢ J =>
    f (ifst x) (isnd x))).mono fun _ h i j =>
      by simpa using h (ipair i j)

theorem future3 {I J K : NSA.Obj.{0}}
    (f : I → J → K → r.C.Zone a) (hf : Legal f) :
    ∀ᶠ n in Filter.atTop, ∀ i j k, Quick (r := r) q.toCompiler (q.stamp n) (f i j k) :=
  (q.future (hf := by exact fun I_1 => plot_fun fun J_1 r_1 x a_1 => Plot.app (Plot.app (Plot.app (hf J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1)
                        (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (ProdObj J K)) J_1) a_1))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ =>
                        ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) K) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ =>
                        ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (ProdObj J K)) J_1) a_1))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ =>
     ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
     (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) K) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2)
     (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
     (GermKit.U.standard Type) Transfer.Prog.empty I) (ProdObj J K)) J_1) a_1))))) (fun x : I ×ᵢ J ×ᵢ K =>
    f (ifst x) (ifst (isnd x)) (isnd (isnd x)))).mono fun _ h i j k =>
      by simpa using h (ipair i (ipair j k))

theorem future4 {I J K L : NSA.Obj.{0}}
    (f : I → J → K → L → r.C.Zone a) (hf : Legal f) :
    ∀ᶠ n in Filter.atTop, ∀ i j k l, Quick (r := r) q.toCompiler (q.stamp n) (f i j k l) :=
  (q.future (hf := by exact fun I_1 => plot_fun fun J_1 r_1 x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (hf J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1)
                        (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (ProdObj J (ProdObj K L))) J_1) a_1))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2)
                        (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) (ProdObj K L)) J_1) (Transfer.Prog.plot_read
                        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
                        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (ProdObj J (ProdObj K L))) J_1) a_1)))))
                        (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto
                        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty K) L) J_1) (Transfer.Prog.plot_read
                        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
                        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) (ProdObj K L)) J_1) (Transfer.Prog.plot_read
                        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
                        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (ProdObj J (ProdObj K L))) J_1) a_1)))))))
                        (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
     (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty K) L) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) (ProdObj K L)) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (ProdObj J (ProdObj K L))) J_1) a_1))))))) (fun x : I ×ᵢ J ×ᵢ K ×ᵢ L =>
    f (ifst x) (ifst (isnd x)) (ifst (isnd (isnd x))) (isnd (isnd (isnd x))))).mono fun _ h i j k l =>
      by simpa using h (ipair i (ipair j (ipair k l)))

end Cold

open Obj Cable

namespace Booth
variable (b : Booth) {w : b.W} {U : b.Q.C.Zone (core w)}

structure Fresh (b : Booth) {w : b.W} (U : b.Q.C.Zone (core w)) : Prop where
  has : (b.room w).Has U
  quick : Quick (r := b.reel) b.pair.cold.toCompiler b.s.start U

theorem fresh_cheap (k : b.Fresh U) : b.s.spool.Cheap (b.white U) := by
  constructor
  · intro _ i j _
    exact le_rfl
  · intro _ _ _ j _
    simp only [b.frame_white k.has]
    refine k.quick.fast.relax (fun i => ?_)
    change b.s.start ≤ b.s.budget (j i)
    unfold Shoot.budget
    linarith [(Shoot.bounds (j i)).1]

def ice (U : b.Q.C.Zone (core w)) (k : b.Fresh U) : b.C.Zone w :=
  b.s.spool.project b.t (b.white U) (b.fresh_cheap k).dubs

theorem hit_ice (k : b.Fresh U) : b.pale.Hit U (b.ice U k) :=
  ⟨k.has,b.s.spool.screens ..⟩

set_option maxRecDepth 100000 in
theorem legal_ice : Legal (@ice b) := by unfold ice; (set_option backward.isDefEq.respectTransparency false in
                                                               have q9 := high b
                                                               let q10 := b.Q.C
                                                               have q27 := instSizedColdT b
                                                               have q28 := instReadySpoolST b
                                                               let q29 := Spool.low (Shoot.spool (s b)) (t b)
                                                               have q34 := fun {q30 : W b} (q31 : q10.Zone (core q30)) (q32 : Fresh b q31) => @Spool.Cheap.dubs _ _ _ (t b) _ _ (fresh_cheap _ q32)
                                                               exact fun (q1 : Probe) => have q38 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → W b) (q5 : Plot q4) => have q36 := (fun (q6 : Probe)
                                                                 (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : (j : NSA.Obj.El q6.obj) → q10.Zone (core (q4 (ieval q7 j)))) (q11 : Plot q8) => have q26 := (fun (q12 : Probe) (q13 : NSA.Obj.El
                                                                 (Arr q12.obj q6.obj)) (q14 : ∀ (j : NSA.Obj.El q12.obj), Fresh b (q8 (ieval q13 j))) (q15 : Plot q14) => have q16 := (@Spool.legal_project _ _ _ _ (instSizedColdT b)
                                                                 (instReadySpoolST b) q12 :); have q17 := (Plot.app (@legal_ieval_const q12.obj q6.obj q13 q12) (plot_id q12) :); have q18 := (Plot.app
                                                                 (@legal_ieval_const q6.obj q2.obj q7 q12) q17 :); have q19 := (Plot.app q16 (Plot.app (Plot.asLegal q5 q12) q18) :); have q20 := (Plot.app (legal_white b q12) (Plot.app
                                                                 (Plot.asLegal q5 q12) q18) :); have q21 := (Plot.app q20 (Plot.app (Plot.asLegal q11 q12) q17) :); have q24 := (fun (q22 : NSA.Obj.El q12.obj) => @Spool.Cheap.dubs _ _ _
                                                                 (t b) _ _ (fresh_cheap _ (q14 q22)) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q19 q21) q24 (@plot_proof q12 _ q24) :) :); (@plot_fun q6 (fun i => Fresh b (q8 i)) (fun i x =>
                                                                 q29.Zone (q4 (ieval q7 i))) (trivialSpace Unit) ((C b).zoneSpace) (fun i => instLawTrivialSpaceUnit (Fresh b (q8 i))) (fun i x => q29.zoneLaw (q4 (ieval q7 i))) (fun i k =>
                                                                 Spool.project (Shoot.spool (s b)) (t b) (white b (q8 i)) (q34 (q8 i) k)) q26 :) :); (@plot_fun q2 (fun i => q10.Zone (core (q4 i))) (fun i x => Fresh b x → q29.Zone
                                                                 (q4 i)) q10.zoneSpace (Space.hom (trivialSpace Unit) (C b).zoneSpace) (fun i => q10.zoneLaw (core (q4 i))) (fun i x => instLawForallHom) (fun i U k => Spool.project
                                                                 (Shoot.spool (s b)) (t b) (white b U) (q34 U k)) q36 :) :); (@plot_fun q1 (fun i => W b) (fun i x => (U : q10.Zone (core x)) → Fresh b U → q29.Zone x) (internalSpace Dyn)
                                                                                                                                (Space.hom q10.zoneSpace (Space.hom (trivialSpace Unit) (C b).zoneSpace)) (fun i => instLawInternalSpaceDyn)
                                                                                                                                (fun i x => instLawForallHom) (fun i {w} U k => Spool.project (Shoot.spool (s b)) (t b) (white b U)
                                                                                                                                (q34 U k)) q38 :))

theorem beat (k : b.Fresh U) {u : b.C.Zone w} (e : b.pale.Hit U u) :
    (b.gauge.ht u).val ≤ₐ[b.L.v] (b.Q.ht U / b.s.unit).val := by
  have h := b.ht_vs _ (b.fresh_cheap k) e.screens
  rw [total_sum] at h
  simp only [b.frame_white k.has] at h
  rw [b.s.sum_const] at h
  rw [← mul_div_mul_left _ _ b.s.count_pos.ne']
  exact h

theorem beat_zero (k : b.Fresh U) {u : b.C.Zone w} (e : b.pale.Hit U u) (h : b.Q.ht U = 0) :
    b.gauge.ht u = 0 := by
  have w := b.beat k e
  rw [h,zero_div] at w
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := light b
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Scale.R.val ((gauge b).ht u)
   let q7 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q6 (@Scale.R.val b.L 0)
   let q8 := @Tropic.Basis.mk q5 (nat_lit 11) (@Tropic.fork q5 (nat_lit 2) (@Tropic.fork q5 (nat_lit 0) (fun (x16 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q6
     (@Scale.R.val b.G 0)) 0) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q7)) (@Tropic.fork q5 (nat_lit 3) (fun h => q6) (@Tropic.fork q5 (nat_lit 4) (fun h => Tropic.Step.zero q5) (fun (x16 : ℕ) => @Tropic.Op.sub q5 (@max
     (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q6 (@Scale.R.val b.G 0)) 0) q7))))
   have q9 := Tropic.spot_intro q5 q8 4 (Tropic.Step.zero q5) 11 rfl rfl
   have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q8 2 q7 11 rfl rfl) _ _ q9 _ _ (Tropic.spot_intro q5 q8 3 q6 11 rfl rfl) (Tropic.Op.subRow q5 q6 (Tropic.Step.zero q5))
   have q11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 5 _ 11 rfl rfl) q7 _ (Tropic.spot_intro q5 q8 2 q7 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q8 0 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q7))
   have q12 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11)
   have q13 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
   have q14 := Tropic.Lin.plus _ _ _ _ _ q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q9 q13)
   have q16 := Tropic.Lin.ofGood _ _ true q6 false _ _ (@Tropic.spot_intro q5 q8 5 _ 11 rfl rfl) (Tropic.Op.maxX q5 q7 (Tropic.Step.zero q5))
   have q19 := @QGauge.ht_nonneg _ _ _ q2 b.d (Reel.sig (reel b)) (gauge b) qi1 u
   have q20 := @Iff.mp _ (Tropic.Good q5 true false q6) (@RTrop.le b.L 0 ((gauge b).ht u)) q19
   let q29 := Tropic.Step.two q5
   have q30 := Tropic.spot_intro q5 q8 1 (Tropic.Step.one q5) 11 rfl rfl
   have q40 := Tropic.checked q5 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) 1))) 11 rfl rfl
   have q45 := Tropic.spot_intro q5 q8 0 (@max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q6 (@Scale.R.val b.G 0)) 0) 11 rfl rfl
   have q46 := @Iff.mp _ (@Not (@Tropic.Cmp q5 (Scale.v b.L) (Tropic.Step.one q5) (@max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q6 (@Scale.R.val b.G 0)) 0)))
     (@Iff.refl _) w
   have q47 := Tropic.checked q5 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))) 11 rfl rfl
   have q49 := fun (q1 : ¬(gauge b).ht u = 0) => have q22 := (fun (q18 : Tropic.Good q5 true true q6) => have q21 := (@Iff.mpr _ (Tropic.Good q5 false false q6) (@RTrop.eq b.L ((gauge b).ht u) 0) (Tropic.Step.sign_zero _ _ q20 q18) :);
     (q1 q21 :) :); have q24 := (fun (q3 : @Not (@Tropic.Promo q5 true q6 (@max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q6 (@Scale.R.val b.G 0)) 0))) =>
     have q15 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q8 0 _ 11 rfl rfl) q3 :); have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q15 (Tropic.Pack.spot (Nat.pow 11 5)) q16 :);
     (Tropic.Lin.finish q5 q8 true q6 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q5 _ 3 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 5))))
     (Tropic.Lin.plus _ _ _ _ _ q14 _ q17) 0 (@Tropic.checked q5 q8 _ 11 rfl rfl) q22 :) :); have q25 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q24) :); have q28 := (fun (q26 : Tropic.Good q5 false false q6) => q1
     (@Iff.mpr _ _ (@RTrop.eq b.L ((gauge b).ht u) 0) q26) :); have q33 := (fun (q31 : ¬Tropic.Cmp q5 (Scale.v b.L) (Tropic.Step.one q5) q7) => @Iff.mp _ (¬¬Grow (Scale.v b.L) 1 q7) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap _ _ _)
     (@Iff.mpr _ _ (@Iff.refl _) q28)) (@Iff.mpr _ _ (@Iff.refl _) q31) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ (Tropic.spot_intro q5 q8 2 q7 11 rfl rfl) (Classical.byContradiction q33) (@Tropic.Step.cmp_z q5 _ _ _ (@Iff.mp _ _
     (@Iff.refl _) w)) (Tropic.Mag.rootMark q5 (Scale.v b.L)) :); have q36 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) (@Tropic.Step.cmp_z q5 _ _ _ (@Iff.mp _ _ (@Iff.refl _) w)) :); have q42 := (fun
     (q35 : ¬Tropic.Cmp q5 q29 q7 q6) => have q37 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q8 3 q6 11 rfl rfl) q35 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4))
     (Tropic.Lin.ofGood _ _ false q7 false _ _ q9 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q8 _ q7 _ (@Tropic.Lin.rzNeg q5 q8 _ q10)) _ q38 :);
     (Tropic.Lin.finish q5 q8 false q7 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q8 2 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
     (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q39 0 q40 q36 :) :);
     have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q8 2 q7 11 rfl rfl) _ _ (Tropic.spot_intro q5 q8 3 q6 11 rfl rfl) (Classical.byContradiction q42) q36 (Tropic.Mag.twoMark q5 (Scale.v b.L)) :);
     have q44 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q8 _ q29 q6 _ (Tropic.spot_intro q5 q8 3 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q8 0 _ 11 rfl rfl) q25 q28 (@Tropic.Mag.twoMark q5 _)) _ q43 :);
     have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ q45 _ _ q30 q46 (Tropic.Step.cmp_link _ q29 _ _ q25 q28) _ (Tropic.Mag.plus _ _ _ _ q34 _ q44) q47 :); (Tropic.Mag.finish _ _ q48 :)
   exact Classical.byContradiction q49)

end Booth
