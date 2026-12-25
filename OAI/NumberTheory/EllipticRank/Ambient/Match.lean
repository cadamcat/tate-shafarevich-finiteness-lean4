-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Snapshot
public import OAI.NumberTheory.EllipticRank.Geo.Goal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA
open Housing

def StageData.like (a b : StageData) : Prop :=
  a.k = b.k ∧ (@Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma ((_ : PUnit.{1}) × StationField) (fun (ρ : (_ : PUnit.{1}) × StationField) => @Kit (delta% ρ.2).K _ (((fun hpb0 => (by
                  (set_option backward.isDefEq.respectTransparency false in
                   exact NF.kits._proof_1 (⟨PUnit.unit, hpb0.snd⟩)))) : ∀ (ρ : (_ : PUnit.{1}) × StationField), NumberField (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% ρ.2)).2))) ρ))) (fun ρ => StationField)) (fun (ρ : @Sigma (@Sigma ((_ : PUnit.{1}) × StationField) (fun (ρ : (_ : PUnit.{1}) × StationField) => @Kit (delta% ρ.2).K _ (((fun hpb0 => (by
                  (set_option backward.isDefEq.respectTransparency false in
                   exact NF.kits._proof_1 (⟨PUnit.unit, hpb0.snd⟩)))) : ∀ (ρ : (_ : PUnit.{1}) × StationField), NumberField (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% ρ.2)).2))) ρ))) (fun ρ => StationField)) => @Kit (delta% ρ.2).K _ (((fun hpb0 => (by
                  (set_option backward.isDefEq.respectTransparency false in
                   exact NF.kits._proof_1 (⟨PUnit.unit, hpb0.snd⟩)))) : ∀ (ρ : @Sigma (@Sigma ((_ : PUnit.{1}) × StationField) (fun (ρ : (_ : PUnit.{1}) × StationField) => @Kit (delta% ρ.2).K _ (NF.kits._proof_1 ⟨PUnit.unit, (delta% ρ.2)⟩))) (fun ρ => StationField)), @NumberField (@StationField.K ((delta% (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% ρ.2)).2))) _) ρ))) (fun (ρ : @Sigma (@Sigma (@Sigma ((_ : PUnit.{1}) × StationField) (fun (ρ : (_ : PUnit.{1}) × StationField) => @Kit (delta% ρ.2).K _ (((fun hpb0 => (by
                  (set_option backward.isDefEq.respectTransparency false in
                   exact NF.kits._proof_1 (⟨PUnit.unit, hpb0.snd⟩)))) : ∀ (ρ : (_ : PUnit.{1}) × StationField), NumberField (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% ρ.2)).2))) ρ))) (fun ρ => StationField)) (fun (ρ : @Sigma (@Sigma ((_ : PUnit.{1}) × StationField) (fun (ρ : (_ : PUnit.{1}) × StationField) => @Kit (delta% ρ.2).K _ (((fun hpb0 => (by
                  (set_option backward.isDefEq.respectTransparency false in
                   exact NF.kits._proof_1 (⟨PUnit.unit, hpb0.snd⟩)))) : ∀ (ρ : (_ : PUnit.{1}) × StationField), NumberField (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% ρ.2)).2))) ρ))) (fun ρ => StationField)) => @Kit (delta% ρ.2).K _ (((fun hpb0 => (by
                  (set_option backward.isDefEq.respectTransparency false in
                   exact NF.kits._proof_1 (⟨PUnit.unit, hpb0.snd⟩)))) : ∀ (ρ : @Sigma (@Sigma ((_ : PUnit.{1}) × StationField) (fun (ρ : (_ : PUnit.{1}) × StationField) => @Kit (delta% ρ.2).K _ (NF.kits._proof_1 ⟨PUnit.unit, (delta% ρ.2)⟩))) (fun ρ => StationField)), @NumberField (@StationField.K ((delta% (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% ρ.2)).2))) _) ρ))) => @HEq (@Kit (delta% (delta% (delta% (delta% ρ.1).1).1).2).K _ (((fun hpb0 => (by
                  (set_option backward.isDefEq.respectTransparency false in
                   exact NF.kits._proof_1 (⟨PUnit.unit, hpb0.fst.fst.fst.snd⟩)))) : ∀ (ρ : @Sigma (@Sigma (@Sigma ((_ : PUnit.{1}) × StationField) (fun (ρ : (_ : PUnit.{1}) × StationField) => @Kit (delta% ρ.2).K _ (NF.kits._proof_1 ⟨PUnit.unit, (delta% ρ.2)⟩))) (fun ρ => StationField)) (fun (ρ : @Sigma (@Sigma ((_ : PUnit.{1}) × StationField) (fun (ρ : (_ : PUnit.{1}) × StationField) => @Kit (delta% ρ.2).K _ (NF.kits._proof_1 ⟨PUnit.unit, (delta% ρ.2)⟩))) (fun ρ => StationField)) => @Kit (delta% ρ.2).K _ (NF.kits._proof_1 ⟨PUnit.unit, (delta% ρ.2)⟩))), @NumberField (@StationField.K ((delta% (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% (delta% (delta% (delta% ρ.1).1).1).2)).2))) _) ρ)) (delta% (delta% (delta% ρ.1).1).2) (@Kit (delta% (delta% ρ.1).2).K _ (((fun hpb0 => (by
                  (set_option backward.isDefEq.respectTransparency false in
                   exact NF.kits._proof_1 (⟨PUnit.unit, hpb0.fst.snd⟩)))) : ∀ (ρ : @Sigma (@Sigma (@Sigma ((_ : PUnit.{1}) × StationField) (fun (ρ : (_ : PUnit.{1}) × StationField) => @Kit (delta% ρ.2).K _ (NF.kits._proof_1 ⟨PUnit.unit, (delta% ρ.2)⟩))) (fun ρ => StationField)) (fun (ρ : @Sigma (@Sigma ((_ : PUnit.{1}) × StationField) (fun (ρ : (_ : PUnit.{1}) × StationField) => @Kit (delta% ρ.2).K _ (NF.kits._proof_1 ⟨PUnit.unit, (delta% ρ.2)⟩))) (fun ρ => StationField)) => @Kit (delta% ρ.2).K _ (NF.kits._proof_1 ⟨PUnit.unit, (delta% ρ.2)⟩))), @NumberField (@StationField.K ((delta% (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% (delta% ρ.1).2)).2))) _) ρ)) (delta% ρ.2)) (@Transfer.Prog.push (@Sigma (@Sigma ((_ : PUnit.{1}) × StationField) (fun (ρ : (_ : PUnit.{1}) × StationField) => @Kit (delta% ρ.2).K _ (((fun hpb0 => (by
                  (set_option backward.isDefEq.respectTransparency false in
                   exact NF.kits._proof_1 (⟨PUnit.unit, hpb0.snd⟩)))) : ∀ (ρ : (_ : PUnit.{1}) × StationField), NumberField (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% ρ.2)).2))) ρ))) (fun ρ => StationField)) (fun (ρ : @Sigma (@Sigma ((_ : PUnit.{1}) × StationField) (fun (ρ : (_ : PUnit.{1}) × StationField) => @Kit (delta% ρ.2).K _ (((fun hpb0 => (by
                  (set_option backward.isDefEq.respectTransparency false in
                   exact NF.kits._proof_1 (⟨PUnit.unit, hpb0.snd⟩)))) : ∀ (ρ : (_ : PUnit.{1}) × StationField), NumberField (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% ρ.2)).2))) ρ))) (fun ρ => StationField)) => @Kit (delta% ρ.2).K _ (((fun hpb0 => (by
                  (set_option backward.isDefEq.respectTransparency false in
                   exact NF.kits._proof_1 (⟨PUnit.unit, hpb0.snd⟩)))) : ∀ (ρ : @Sigma (@Sigma ((_ : PUnit.{1}) × StationField) (fun (ρ : (_ : PUnit.{1}) × StationField) => @Kit (delta% ρ.2).K _ (NF.kits._proof_1 ⟨PUnit.unit, (delta% ρ.2)⟩))) (fun ρ => StationField)), @NumberField (@StationField.K ((delta% (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% ρ.2)).2))) _) ρ)) (NF.kits (delta% b.1)) (@Transfer.Prog.push (@Sigma ((_ : PUnit.{1}) × StationField) (fun (ρ : (_ : PUnit.{1}) × StationField) => @Kit (delta% ρ.2).K _ (((fun hpb0 => (by
                  (set_option backward.isDefEq.respectTransparency false in
                   exact NF.kits._proof_1 (⟨PUnit.unit, hpb0.snd⟩)))) : ∀ (ρ : (_ : PUnit.{1}) × StationField), NumberField (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% ρ.2)).2))) ρ))) (fun ρ => StationField) (fixed StationField) (@Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun (ρ : (_ : PUnit.{1}) × StationField) => @Kit (delta% ρ.2).K _ (((fun hpb0 => (by
                  (set_option backward.isDefEq.respectTransparency false in
                   exact NF.kits._proof_1 (⟨PUnit.unit, hpb0.snd⟩)))) : ∀ (ρ : (_ : PUnit.{1}) × StationField), NumberField (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% ρ.2)).2))) ρ)) (NF.kits (delta% a.1)) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% a.1)) (delta% a.2)) (delta% b.1)) (delta% b.2))) ∧
  a.K0 = b.K0 ∧ a.n = b.n ∧ a.bar = b.bar ∧ a.L = b.L ∧ a.primes = b.primes ∧ a.q = b.q

theorem StageData.match_of_like {a b} (h : StageData.like a b) : a = b := by
  rcases a with ⟨k,x,K0,n,bar,L,p,q⟩
  rcases b with ⟨l,y,K0',n',bar',L',p',q'⟩
  simp only [like] at h
  rcases h with ⟨rfl,h,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have : x = y := by (suffices qqq0 : ∀ (x29 : StationField), ∀ (x30 : @Kit x29.K _ (NF.kits._proof_1 ⟨PUnit.unit, x29⟩)), ∀ (x31 : @Kit x29.K _ (NF.kits._proof_1 ⟨PUnit.unit, x29⟩)), (@HEq (@Kit x29.K _ (like._proof_3
                        ⟨⟨⟨⟨PUnit.unit, x29⟩, x30⟩, x29⟩, x31⟩)) x30 (@Kit x29.K _ (like._proof_4 ⟨⟨⟨⟨PUnit.unit, x29⟩, x30⟩, x29⟩, x31⟩)) x31) → x30 = x31 from (by
                         set_option backward.isDefEq.respectTransparency false in
                         have qq27 := fun (qq1 : ShelfModel.Stage) => have qq25 := (fun (qq2 : ShelfModel.Sample → StationField) (qq3 : Rep qq1 k qq2) => have qq23 := (fun (qq4 : Reidx qq1) (qq5 : (i : ShelfModel.Sample) → Kit (qq2
                           (qq4.run i)).K) (qq6 : Rep qq4.stage x qq5) => have qq21 := (fun (qq7 : Reidx qq4.stage) (qq8 : (i : ShelfModel.Sample) → Kit (qq2 (qq4.run (qq7.run i))).K) (qq9 : Rep qq7.stage y qq8) =>
                           have qq10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => qq2 (qq4.run (qq7.run i))) (@Transfer.Prog.models_empty qq7.stage) (Rep.reidx (Rep.reidx qq3 qq4) qq7) :);
                           have qq11 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.2.K) (NF.kits k) _ x _ (fun i => qq5 (qq7.run i)) qq10 (Rep.reidx qq6 qq7) :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                           (fixed StationField) _ k _ (fun i => qq2 (qq4.run (qq7.run i))) qq11 (Rep.reidx (Rep.reidx qq3 qq4) qq7) :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.2.K) (NF.kits k) _ y _ qq8 qq12 qq9 :);
                           have qq14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.1.2 ≍ ρ.2) _ _ qq13 :); have qq20 := (fun (qq15 : Reidx qq7.stage) (qq16 : ∀ (i : ShelfModel.Sample), qq5 (qq7.run (qq15.run i)) ≍ qq8 (qq15.run i)) =>
                           have qq18 := (fun (qq17 : ShelfModel.Sample) => qqq0 _ _ _ (qq16 qq17) :); have qq19 := (Transfer.finish _ _ (@Transfer.tr_eq _ _ _ x y _ _ (@Rep.reidx _ _ _ x _ (Rep.reidx qq6 qq7) qq15)
                           (@Rep.reidx _ _ _ y qq8 qq9 qq15)) qq18 :); (Transfer.doneBase qq15.stage _ qq19 :) :); (Transfer.dischargeProof _ _ _ h _ qq14 qq20 :) :); (Transfer.discharge _ _ (NF.kits k) _ _
                           (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx qq1 _ _ k qq2 qq3 qq4))) qq21 :) :); (Transfer.discharge _ _ (NF.kits k) _ _
                           (@Transfer.Prog.rep_readType qq1 _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ k _ qq2 (@Transfer.Prog.models_empty qq1) qq3)) qq23 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) StationField) qq25 :)
                         exact Transfer.doneClose _ _ qq27); clear k x y h; intro k x y h); exact eq_of_heq h
  subst y; rfl

theorem Soundstage.match_of_stage {a b : Soundstage}
    (h : a.toStageData = b.toStageData) : a = b := by
  cases a; cases b; congr

theorem veto_match {l} {a b : (fixed Env)} {u : (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty a))} {v : 
                                                              (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty b))}
    (h : Geo.Veto l a u) (e : a = b) (s : (Transfer.Prog.readProp ((ρ : (_ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Env) × Stock (delta% ρ.2).d) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) ≍ (delta% ρ.2)) (Transfer.Prog.push
      ((_ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
      (fixed Env) Transfer.Prog.empty b)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Env) (fixed Env) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
      (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty a)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
      (fixed Env) Transfer.Prog.empty a) u) b) v))) : Geo.Veto l b v := by
  subst b
  have : u = v := by (suffices q0 : ∀ {a : Env} {u v : Stock a.d}, u ≍ v → u = v from (by
                         set_option backward.isDefEq.respectTransparency false in
                         let q7 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty a)
                         have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Env) (q3 : Rep q1 a q2) => have q24 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Stock (q2 (q4.run i)).d)
                           (q6 : Rep q4.stage u q5) => have q21 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Stock (q2 (q4.run (q8.run i))).d) (q10 : Rep q8.stage v q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                           Env) (fixed Env) _ a _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q7 _ u _
                           (fun i => q5 (q8.run i)) q11 (Rep.reidx q6 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ a _ (fun i => q2 (q4.run (q8.run i))) q12 (Rep.reidx (Rep.reidx q3 q4) q8) :);
                           have q14 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q7 _ v _ q9 q13 q10 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.1.2 ≍ ρ.2) _ _ q14 :); have q20 := (fun (q16 : Reidx q8.stage)
                           (q17 : ∀ (i : ShelfModel.Sample), q5 (q8.run (q16.run i)) ≍ q9 (q16.run i)) => have q19 := (Transfer.finish _ _ (@Transfer.tr_eq _ q7 _ u v _ _ (@Rep.reidx _ q7 _ u _ (Rep.reidx q6 q8) q16)
                           (@Rep.reidx _ q7 _ v q9 q10 q16)) (fun (q18 : ShelfModel.Sample) => q0 (q17 q18)) :); (Transfer.doneBase q16.stage _ q19 :) :); (Transfer.dischargeProof _ _ _ s _ q15 q20 :) :);
                           have q22 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ a _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ =>
                           Stock ρ.2.d) _ _ q22 :); (Transfer.discharge _ _ _ _ _ q23 q21 :) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ a _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                           have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q25 :); (Transfer.discharge _ _ _ _ _ q26 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Env) q27 :)
                         exact Transfer.doneClose _ _ q29); clear a u h v s; intro a u v s); exact eq_of_heq s
  subst v; exact @h

end OAI.NumberTheory.EllipticRank.Casting
