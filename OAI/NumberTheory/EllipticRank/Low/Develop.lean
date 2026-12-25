-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Lag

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

attribute [local instance] topSmall

def mask (Y : s.J → r.C.Zone (core a)) (j k : s.J) :=
  if tick k ≤ tick j then Y k else ⊥

theorem legal_mask : Legal (@mask r q s) := by unfold mask; exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun fun J_2 r_3 x_2 a => plot_fun fun J_3 r_4 x_3 a => plot_ite (Transfer.Prog.plot_readProp
                                                 ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
                                                 (legal_auto Transfer.Prog.empty J_3) (Plot.app (legal_tick J_3) ‹Plot x_3›)) (Plot.app (legal_tick J_3) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3)
                                                 (plot_id J_3)))))) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))) ‹Plot x_3›) (Plot.app
  (Zone.legal_bot J_3) (Plot.app (legal_core J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))))

def plate (Y : s.J → r.C.Zone (core a)) (j : s.J) :=
  (Zone.pi (s.mask Y j)).image (Knobs.codiag _ _)

theorem legal_plate : Legal (@plate r q s) := by unfold plate; exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun fun J_2 r_3 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_image J_2) (Plot.app
                                                   (Plot.app (Plot.app (Knobs.Coherent.legal_pi J_2) (legal_auto (Shoot.J s) J_2)) (plot_proof fun i => r.K.arity)) (plot_fun fun J_3 r_4 x_3 a => Plot.app (legal_core J_3) (Plot.app
                                                   (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))))) (Plot.app (legal_core J_2)
                                                   (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (Plot.app (Plot.app
                                                   (Zone.legal_pi J_2) (legal_auto (Shoot.J s) J_2)) (plot_proof fun i => small s)) (plot_fun fun J_3 r_4 x_3 a => Plot.app (legal_core J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
                                                   (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))))) (Plot.app (Plot.app (Plot.app (legal_mask s J_2) (Plot.app
                                                   (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
                                                   (legal_ieval_const r_3 J_2) (plot_id J_2)))) ‹Plot x_2›))) (Plot.app (Plot.app (Plot.app (Knobs.legal_codiag J_2) (legal_auto (Shoot.J s) J_2)) (plot_proof fun i => r.K.arity)) (Plot.app
  (legal_core J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))))

def develop (Y : s.J → r.C.Zone (core a)) (hY : Legal Y) : Film s.hall a :=
  Film.showFrames (fun j => (s.plate Y j ⊓ (bay a).num) ⊔ (bay a).den)
    (by exact fun I => plot_fun fun J r_1 x a_1 => Plot.app (Plot.app (Plot.app (Zone.legal_sup J) (legal_auto (core a) J)) (Plot.app (Plot.app (Plot.app (Zone.legal_inf J) (legal_auto (core a) J)) (Plot.app (Plot.app (Plot.app
          (legal_plate s J) (legal_auto a J)) (hY J)) ‹Plot x›)) (legal_auto (bay a).num J))) (legal_auto (bay a).den J)) (fun _ => le_sup_right) (fun _ => sup_le inf_le_right (bay a).le)

theorem develops {Y : s.J → r.C.Zone (core a)} (hY : Legal Y) :
    s.Rising (s.develop Y hY) := by
  intro i j le
  have m (k) : s.mask Y i k ≤ s.mask Y j k := by
    unfold mask; split
    · rename_i h; rw [if_pos (h.trans le)]
    · exact bot_le
  have p : s.plate Y i ≤ s.plate Y j := Zone.image_mono _ (Zone.pi_mono (hW := by exact fun I => plot_fun fun J r_1 x a_1 => legal_auto (core a) J)
    (hV := by exact fun I => Plot.app (Plot.app (Plot.app (legal_mask s I) (legal_auto a I)) (hY I)) (legal_auto j I)) m)
  exact sup_le_sup (inf_le_inf p le_rfl) le_rfl

theorem le_plate {Y : s.J → r.C.Zone (core a)} (hY : Legal Y) (j) :
    Y j ≤ s.plate Y j := by
  refine Zone.le_iff.mpr fun x hx => Zone.mem_image.mpr
    ⟨r.C.act (Knobs.single (fun _ => core a) j) x, ?_, ?_⟩
  · rw [Zone.mem_pi (hW := by exact fun I => plot_fun fun J r_1 x a_1 => legal_auto (core a) J) (hU := by exact fun I => Plot.app (Plot.app (Plot.app (legal_mask s I) (legal_auto a I)) (hY I)) (legal_auto j I))]
    intro i; by_cases e : i = j
    · subst i; rw [Pin.eval_act_single_self (hW := by exact fun I => plot_fun fun J r_1 x a_1 => legal_auto (core a) J),mask,if_pos le_rfl]
      exact hx
    · rw [Pin.eval_act_single_of_ne (hW := by exact fun I => plot_fun fun J r_1 x a_1 => legal_auto (core a) J) e]; simp
  · rw [← HX.act_comp,Knobs.Coherent.codiag_single,HX.act_id]

theorem positive {Y : s.J → r.C.Zone (core a)} (hY : Legal Y)
    {U : Film s.hall a} (e : Y = U.frame) (h : s.Rising U) :
    s.develop Y hY = U := by
  subst Y
  apply Film.byFrame
  intro j
  have e : s.plate U.frame j = U.frame j := by
    refine le_antisymm ?_ (s.le_plate hY j)
    refine le_trans ?_ (Zone.image_codiag_le s.J (U.frame j))
    refine Zone.image_mono _ (Zone.pi_mono (hW := by exact fun I => plot_fun fun J r_1 x a_1 => legal_auto (core a) J) (hV := by exact fun I => plot_fun fun J r_1 x a_1 => legal_auto (Film.frame U j) J) (fun k => ?_))
    unfold mask; split
    · exact h ‹_›
    · exact bot_le
  change (s.plate U.frame j ⊓ _ ⊔ _) = _
  rw [e]
  erw [inf_eq_left.mpr (U.hi j),sup_eq_left.mpr (U.lo j)]

def Negative {I : NSA.Obj.{3}} {A : I → r.sig.Wire}
    (Y : ∀ i, s.J → r.C.Zone (core (A i))) : Prop :=
  ∀ ⦃K : NSA.Obj.{3}⦄ (u : K → I), IsInternal u →
    ∀ j : K → s.J, IsInternal j →
      q.Fast (fun k => s.budget (j k)) (fun k => Y (u k) (j k))

theorem leg {I : NSA.Obj.{3}} {A : I → r.sig.Wire}
    {Y : ∀ i, s.J → r.C.Zone (core (A i))} (hY : s.Negative Y) (i) :
    Legal (Y i) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → NSA.Obj.El (J s)), Plot x → Plot fun i_1 => Y i (x i_1) from fun I => plot_fun fun J r_1 x a => h J x ‹Plot x›
  refine fun P j hj => (?_ : Plot fun i_1 => Y i (j i_1))
  exact plot_iff_legal.mpr ((hY (fun _ => i) (by (set_option backward.isDefEq.respectTransparency false in
                                                  have qq41 := fun (qq1 : ShelfModel.Stage) => have qq39 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 P.obj qq2) => have qq37 := (fun (qq4 : ShelfModel.Sample → Type 3)
                                                    (qq5 : Rep qq1 I qq4) => have qq36 := (fun (qq6 : Reidx qq1) (qq7 : (i : ShelfModel.Sample) → qq4 (qq6.run i)) (qq8 : Rep qq6.stage i qq7) => have qq9 := (Transfer.Prog.models_push _
                                                    (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => qq2 (qq6.run i)) (@Transfer.Prog.models_empty qq6.stage) (Rep.reidx qq3 qq6) :);
                                                    have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => qq4 (qq6.run i)) qq9 (Rep.reidx qq5 qq6) :);
                                                    have qq11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq10 :); have qq30 := (fun (qq12 : NSA.Obj.El (Arr P.obj I)) (qq13 : Reidx qq6.stage)
                                                    (qq14 : (i : ShelfModel.Sample) → qq2 (qq6.run (qq13.run i)) → qq4 (qq6.run (qq13.run i))) (qq15 : Rep qq13.stage qq12 qq14) => have qq28 := (fun (qq16 : NSA.Obj.El P.obj)
                                                    (qq17 : Reidx qq13.stage) (qq18 : (i : ShelfModel.Sample) → qq2 (qq6.run (qq13.run (qq17.run i)))) (qq19 : Rep qq17.stage qq16 qq18) => have qq20 := (Rep.reidx (Rep.reidx
                                                    (Rep.reidx qq3 qq6) qq13) qq17 :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => qq2 (qq6.run (qq13.run (qq17.run i))))
                                                    (@Transfer.Prog.models_empty qq17.stage) qq20 :); have qq22 := (Rep.reidx (Rep.reidx (Rep.reidx qq5 qq6) qq13) qq17 :); have qq23 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                    (GermKit.U.standard (Type 3)) _ I _ (fun i => qq4 (qq6.run (qq13.run (qq17.run i)))) qq21 qq22 :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr P.obj I) _ qq12 _
                                                    (fun i => qq14 (qq17.run i)) qq23 (Rep.reidx qq15 qq17) :); have qq25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) P.obj _ qq16 _ qq18 qq24 qq19 :);
                                                    have qq26 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P.obj I qq12 qq16) _ qq25 :); (Transfer.tr_eq _ _ _ (ieval qq12 qq16) _ _ (Rep.reidx (Rep.reidx qq8 qq13) qq17) qq26 :) :);
                                                    (Transfer.tr_all _ _ (fun i_1 => i = ieval qq12 i_1) (fun i i_1 => qq7 (qq13.run i) = qq14 i i_1) (Rep.reidx (Rep.reidx qq3 qq6) qq13) qq28 :) :); have qq31 := (@Transfer.tr_ex qq6.stage
                                                    (Arr P.obj I) (fun i => qq2 (qq6.run i) → qq4 (qq6.run i)) (fun g => ∀ (i_1 : NSA.Obj.El P.obj), i = ieval g i_1) (fun i g => ∀ (i_1 : qq2 (qq6.run i)), qq7 i = g i_1) qq11 qq30 :);
                                                    have qq34 := (fun (qq32 : ShelfModel.Sample) => @AutoInt.solve (qq2 (qq6.run qq32)) (qq4 (qq6.run qq32)) (fun i => qq7 qq32) :); (Transfer.doneBase qq6.stage _
                                                    (Transfer.finish _ _ qq31 qq34) :) :); (Transfer.discharge _ _ _ _ _ qq5 qq36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq37 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq39 :)
                                                  exact AutoInt.of_spec (Transfer.doneClose _ _ qq41))) j hj.internal).legal (ha := by exact fun I => plot_fun fun J r_1 x a => legal_auto (core (A i)) J))

theorem stock {I : NSA.Obj.{3}} {P : Probe} (g : I → P) (A : P → r.sig.Wire)
    {Y : ∀ i, s.J → r.C.Zone (core (A (g i)))} (hY : s.Negative Y)
    (hg : IsInternal g) (hA : Legal A) :
    s.spool.Stock (fun i => s.lag (s.develop (Y i) (s.leg hY i))) := by
  refine Spool.lag_stock (hA := by exact fun I => hA I) g A ?_ (fun _ => le_rfl) (fun _ => s.develops _) hg
  intro K u hu j hj
  have pile := q.toCompiler.fast_pi (hD := by exact fun I => plot_fun fun J r_1 x a => legal_auto (Shoot.J s) J) (hA := by exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => Plot.app (legal_core J_1) (Plot.app (hA J_1)
    (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))) _
    (fun p (_ : s.J) => core (A p)) (fun k => s.mask (Y (u k)) (j k))
    (fun k => s.pos_budget (j k))
    (by
      intro M v hv k hk
      refine q.piece (fun m => tick (k m) ≤ tick (j (v m))) ?_ ?_ ?_
        (hY _ (hu.comp hv) k hk.internal)
        ((q.bot (a := fun p => core (A p)) (by exact fun I => plot_fun fun J r_1 x a => Plot.app (legal_core J) (Plot.app (hA J) ‹Plot x›))).pull _ (hg.comp (hu.comp hv)))
      · obtain ⟨_,rfl⟩ := hk.internal; obtain ⟨_,rfl⟩ := hj; obtain ⟨_,rfl⟩ := hv; (set_option backward.isDefEq.respectTransparency false in
                                                                                    rename_i qqi1 qqi2 qqi3
                                                                                    let qq17 := (hall s).J
                                                                                    have qq92 := fun (qq1 : ShelfModel.Stage) => have qq90 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 M qq2) =>
                                                                                      have qq6 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ M _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :);
                                                                                      have qq88 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 s.n qq4) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s.n _ qq4
                                                                                      (@Transfer.Prog.models_empty qq1) qq5 :); have qq8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq7 :);
                                                                                      have qq9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (J s) _ (fun i => Fin (qq4 i)) qq6 qq8 :);
                                                                                      have qq10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq9 :); have qq86 := (fun (qq11 : Reidx qq1) (qq12 : (i : ShelfModel.Sample) → qq2
                                                                                      (qq11.run i) → Fin (qq4 (qq11.run i))) (qq13 : Rep qq11.stage qqi1 qq12) => have qq84 := (fun (qq14 : ShelfModel.Sample → Type 3)
                                                                                      (qq15 : Rep qq11.stage K qq14) => have qq16 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ K _ qq14
                                                                                      (@Transfer.Prog.models_empty qq11.stage) qq15 :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq17 _ (fun i =>
                                                                                      Fin (qq4 (qq11.run i))) qq16 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                                      (@Transfer.Prog.models_empty qq11.stage) (@Rep.reidx qq1 _ _ s.n qq4 qq5 qq11))) :); have qq19 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                      ρ.1.2 → ρ.2) _ _ qq18 :); have qq82 := (fun (qq20 : Reidx qq11.stage) (qq21 : (i : ShelfModel.Sample) → qq14 (qq20.run i) → Fin (qq4 (qq11.run
                                                                                      (qq20.run i)))) (qq22 : Rep qq20.stage qqi2 qq21) => have qq23 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ M _
                                                                                      (fun i => qq2 (qq11.run (qq20.run i))) (@Transfer.Prog.models_empty qq20.stage) (Rep.reidx (Rep.reidx qq3 qq11) qq20) :);
                                                                                      have qq24 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ K _ (fun i => qq14 (qq20.run i)) qq23
                                                                                      (Rep.reidx qq15 qq20) :); have qq25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq24 :); have qq81 := (fun (qq26 : Reidx qq20.stage)
                                                                                      (qq27 : (i : ShelfModel.Sample) → qq2 (qq11.run (qq20.run (qq26.run i))) → qq14 (qq20.run (qq26.run i))) (qq28 : Rep qq26.stage qqi3 qq27) =>
                                                                                      have qq29 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq11) qq20) qq26 :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                                                      (Type 3)) _ M _ (fun i => qq2 (qq11.run (qq20.run (qq26.run i)))) (@Transfer.Prog.models_empty qq26.stage) qq29 :);
                                                                                      have qq31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq30
                                                                                      (@Transfer.tr_std qq26.stage Type Prop) :); have qq32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq31 :); have qq41 := (Rep.reidx
                                                                                      (Rep.reidx (Rep.reidx qq5 qq11) qq20) qq26 :); have qq75 := (fun (qq33 : NSA.Obj.El (Arr M (fixed Prop))) (qq34 : Reidx qq26.stage)
                                                                                      (qq35 : (i : ShelfModel.Sample) → qq2 (qq11.run (qq20.run (qq26.run (qq34.run i)))) → Prop) (qq36 : Rep qq34.stage qq33 qq35) => have qq54 := (Rep.reidx
                                                                                      (Rep.reidx (Rep.reidx qq15 qq20) qq26) qq34 :); have qq73 := (fun (qq37 : NSA.Obj.El M) (qq38 : Reidx qq34.stage) (qq39 : (i : ShelfModel.Sample) → qq2
                                                                                      (qq11.run (qq20.run (qq26.run (qq34.run (qq38.run i)))))) (qq40 : Rep qq38.stage qq37 qq39) => have qq42 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                                      (fixed ℕ) _ s.n _ (fun i => qq4 (qq11.run (qq20.run (qq26.run (qq34.run (qq38.run i)))))) (@Transfer.Prog.models_empty qq38.stage) (Rep.reidx
                                                                                      (Rep.reidx qq41 qq34) qq38) :); have qq43 := (Rep.reidx (@Rep.reidx _ _ _ qqi1 _ (@Rep.reidx _ _ _ qqi1 _
                                                                                      (@Rep.reidx _ _ _ qqi1 qq12 qq13 qq20) qq26) qq34) qq38 :); have qq44 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                                                      (Type 3)) _ M _ (fun i => qq2 (qq11.run (qq20.run (qq26.run (qq34.run (qq38.run i)))))) (@Transfer.Prog.models_empty qq38.stage) (@Rep.reidx _ _ _ M _
                                                                                      (Rep.reidx qq29 qq34) qq38) :); have qq45 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq42 :); have qq46 := (Transfer.Prog.models_push _
                                                                                      (fun ρ => Type) (GermKit.U.standard Type) _ (J s) _ (fun i => Fin (qq4 (qq11.run (qq20.run (qq26.run (qq34.run (qq38.run i))))))) qq44 qq45 :);
                                                                                      have qq47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr M (J s)) _ qqi1 _ (fun i => qq12 (qq20.run (qq26.run (qq34.run
                                                                                      (qq38.run i))))) qq46 qq43 :); have qq48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) M _ qq37 _ qq39 qq47 qq40 :);
                                                                                      have qq49 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 M (J s) qqi1 qq37) _ qq48 :); have qq50 := (@Transfer.Prog.models_push qq38.stage
                                                                                      ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin s.n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty s.n) (ieval qqi1 qq37)
                                                                                      (fun i => ⟨PUnit.unit, qq4 (qq11.run (qq20.run (qq26.run (qq34.run (qq38.run i)))))⟩) (fun i => qq12 (qq20.run (qq26.run (qq34.run (qq38.run i))))
                                                                                      (qq39 i)) qq42 qq49 :); have qq51 := (Transfer.Prog.rep_read _ _ _ _ _ (@tick._proof_1 s.n (ieval qqi1 qq37)) _ qq50 :);
                                                                                      have qq52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (tick (ieval qqi1 qq37)) _ (fun i => Nat.cast (qq12 (qq20.run (qq26.run (qq34.run
                                                                                      (qq38.run i)))) (qq39 i)).val) (@Transfer.Prog.models_empty qq38.stage) qq51 :); have qq53 := (@tick._proof_1 s.n (ieval qqi2 (ieval qqi3 qq37)) :);
                                                                                      have qq55 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ K _ (fun i => qq14 (qq20.run (qq26.run (qq34.run
                                                                                      (qq38.run i))))) (@Transfer.Prog.models_empty qq38.stage) (Rep.reidx qq54 qq38) :); have qq56 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                      (GermKit.U.standard Type) _ qq17 _ (fun i => Fin (qq4 (qq11.run (qq20.run (qq26.run (qq34.run (qq38.run i))))))) qq55 qq45 :);
                                                                                      have qq57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr K qq17) _ qqi2 _ (fun i => qq21 (qq26.run (qq34.run (qq38.run i)))) qq56
                                                                                      (@Rep.reidx _ _ _ qqi2 _ (@Rep.reidx _ _ _ qqi2 _ (@Rep.reidx _ _ _ qqi2 qq21 qq22 qq26) qq34) qq38) :); have qq58 := (Transfer.Prog.models_push _
                                                                                      (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ K _ (fun i => qq14 (qq20.run (qq26.run (qq34.run (qq38.run i))))) qq44 (Rep.reidx qq54 qq38) :);
                                                                                      have qq59 := (Rep.reidx (@Rep.reidx _ _ _ qqi3 qq27 qq28 qq34) qq38 :); have qq60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                                                                                      (Arr M K) _ qqi3 _ (fun i => qq27 (qq34.run (qq38.run i))) qq58 qq59 :); have qq61 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                      ρ.1.1.2) M _ qq37 _ qq39 qq60 qq40 :); have qq62 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 M K qqi3 qq37) _ qq61 :);
                                                                                      have qq63 := (@Transfer.Prog.models_push qq38.stage ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) K (Transfer.Prog.push
                                                                                      ((_ : (_ : PUnit.{1}) × Type 3) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr K qq17) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type)
                                                                                      (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty K) qq17) qqi2)
                                                                                      (ieval qqi3 qq37) (fun i => ⟨⟨⟨PUnit.unit, qq14 (qq20.run (qq26.run (qq34.run (qq38.run i))))⟩, Fin (qq4 (qq11.run (qq20.run (qq26.run (qq34.run
                                                                                      (qq38.run i))))))⟩, qq21 (qq26.run (qq34.run (qq38.run i)))⟩) (fun i => qq27 (qq34.run (qq38.run i)) (qq39 i)) qq57 qq62 :);
                                                                                      have qq64 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 K qq17 qqi2 (ieval qqi3 qq37)) _ qq63 :);
                                                                                      have qq65 := (@Transfer.Prog.models_push qq38.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin s.n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                                                      (fixed ℕ) Transfer.Prog.empty s.n) (ieval qqi2 (ieval qqi3 qq37)) (fun i => ⟨PUnit.unit, qq4 (qq11.run (qq20.run (qq26.run (qq34.run (qq38.run i)))))⟩)
                                                                                      (fun i => qq21 (qq26.run (qq34.run (qq38.run i))) (qq27 (qq34.run (qq38.run i)) (qq39 i))) qq42 qq64 :); have qq66 := (Transfer.Prog.models_push _
                                                                                      (fun ρ => ℝ) (fixed ℝ) _ (tick (ieval qqi2 (ieval qqi3 qq37))) _ (fun i => Nat.cast (qq21 (qq26.run (qq34.run (qq38.run i))) (qq27 (qq34.run (qq38.run i))
                                                                                      (qq39 i))).val) qq52 (Transfer.Prog.rep_read _ _ _ _ _ qq53 _ qq65) :); have qq67 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq66 :);
                                                                                      have qq68 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq44
                                                                                      (@Transfer.tr_std qq38.stage Type Prop) :); have qq69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr M (fixed Prop)) _ qq33 _ (fun i => qq35
                                                                                      (qq38.run i)) qq68 (Rep.reidx qq36 qq38) :); have qq70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) M _ qq37 _ qq39 qq69 qq40 :);
                                                                                      have qq71 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 M (fixed Prop) qq33 qq37) _ qq70 :); (Transfer.tr_eq _ _ _ (ieval qq33 qq37) _ _
                                                                                      (Transfer.rep_truthData _ _ qq67) qq71 :) :); (Transfer.tr_all _ _ (fun i => truthData (tick (ieval qqi1 i) ≤ tick (ieval qqi2
                                                                                      (ieval qqi3 i))) = ieval qq33 i) (fun (i : ShelfModel.Sample) (i_1 : qq2 (qq11.run (qq20.run (qq26.run (qq34.run i))))) => LE.le (α := ℝ) (Nat.cast (qq12
                                                                                      (qq20.run (qq26.run (qq34.run i))) i_1).val) (Nat.cast (qq21 (qq26.run (qq34.run i)) (qq27 (qq34.run i) i_1)).val) = qq35 i i_1)
                                                                                      (Rep.reidx qq29 qq34) qq73 :) :); have qq76 := (Transfer.tr_ex (Arr M (fixed Prop)) _ (fun g => ∀ (i : NSA.Obj.El M), truthData (tick
                                                                                      (ieval qqi1 i) ≤ tick (ieval qqi2 (ieval qqi3 i))) = ieval g i) (fun (i : ShelfModel.Sample) (g : qq2 (qq11.run (qq20.run (qq26.run i))) → Prop) =>
                                                                                      ∀ (i_1 : qq2 (qq11.run (qq20.run (qq26.run i)))), LE.le (α := ℝ) (Nat.cast (qq12 (qq20.run (qq26.run i)) i_1).val) (Nat.cast (qq21 (qq26.run i)
                                                                                      (qq27 i i_1)).val) = g i_1) qq32 qq75 :); have qq79 := (fun (qq77 : ShelfModel.Sample) => @AutoInt.solve (qq2 (qq11.run (qq20.run (qq26.run qq77)))) Prop
                                                                                      (fun (i : qq2 (qq11.run (qq20.run (qq26.run qq77)))) => LE.le (α := ℝ) (Nat.cast (qq12 (qq20.run (qq26.run qq77)) i).val) (Nat.cast (qq21 (qq26.run qq77)
                                                                                      (qq27 qq77 i)).val)) :); (Transfer.doneBase qq26.stage _ (Transfer.finish _ _ qq76 qq79) :) :); (Transfer.discharge _ _ (Arr M K) _ _ qq25 qq81 :) :);
                                                                                      (Transfer.discharge _ _ (Arr K qq17) _ _ qq19 qq82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq11.stage (Type 4) (Type 3)) qq84 :) :);
                                                                                      (Transfer.discharge _ _ (Arr M (J s)) _ _ qq10 qq86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq88 :) :);
                                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq90 :)
                                                                                    exact AutoInt.of_pred (AutoInt.of_spec (Transfer.doneClose _ _ qq92)))
      · intro m e; exact ⟨if_pos e,s.old e⟩
      · intro m e; exact ⟨if_neg e,s.pos_budget _⟩) (hg.comp hu)
  have push := pile.image (ha := by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J) (legal_auto (Shoot.J s) J)) (plot_proof fun i => r.K.arity)) (plot_fun fun J_1 r_2 x_1 a => Plot.app
    (legal_core J_1) (Plot.app (hA J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))))) (hb := by exact fun I => plot_fun fun J r_1 x a => Plot.app (legal_core J) (Plot.app (hA J) ‹Plot x›))
    (hf := by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Knobs.legal_codiag J) (legal_auto (Shoot.J s) J)) (plot_proof fun i => r.K.arity)) (Plot.app (legal_core J) (Plot.app (hA J) ‹Plot x›))) _ _ (fun p => core
    (A p)) (fun _ => Knobs.codiag _ _) (hg.comp hu)
  have hi := (s.wall hA).2 _ (hg.comp hu) j hj
  have lo := (s.wall hA).1 _ (hg.comp hu) j hj
  have restrict := push.inf (ha := by exact fun I => plot_fun fun J r_1 x a => Plot.app (legal_core J) (Plot.app (hA J) ‹Plot x›)) _ (fun p => core (A p)) (hi.relax (by intro; linarith)) (hg.comp hu)
  have final := restrict.sup (ha := by exact fun I => plot_fun fun J r_1 x a => Plot.app (legal_core J) (Plot.app (hA J) ‹Plot x›)) _ (fun p => core (A p)) (lo.relax (by intro; linarith)) (hg.comp hu)
  exact final.relax (by intro k; change _ ≤ s.budget (j k) + 64; linarith)

end Shoot
