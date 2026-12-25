-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Engine.Decode
public import OAI.NumberTheory.EllipticRank.Engine.Entail

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}
variable {o : Obs G}

open Classical
variable {i j : Owner s} {D E : Board s}

def Board.area (D : Board s) : Region s := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner (delta% ρ.2))) (fun ρ => Set (Alphabet.Store (delta% (delta% ρ.1).2))) (fun ρ => {x | x.owner ∈ (delta% ρ.2)})
  (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Finset (Alphabet.Owner (delta% ρ.2))) (HFinset (owners s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) D) (regions s) (by
                                               (set_option backward.isDefEq.respectTransparency false in
                                                have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                  (fixed Alphabet) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _
                                                  (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (owners s) _ (fun i => Alphabet.Owner (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                  Finset ρ.2) _ _ q6 :); have q15 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner (q2 (q8.run i)))) (q10 : Rep q8.stage D q9) =>
                                                  have q11 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
                                                  have q12 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Owner ρ.2)) (HFinset (owners s)) _ D _ q9 q11 q10 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Set
                                                  (Alphabet.Store ρ.2)) _ _ q11 :); have q14 := (@Transfer.Prog.fits q8.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner ρ.2)) (fun ρ => Set (Alphabet.Store ρ.1.2)) (fun ρ =>
                                                  {x | x.owner ∈ ρ.2}) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Finset (Alphabet.Owner ρ.2)) (HFinset (owners s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                                  (fixed Alphabet) Transfer.Prog.empty s) D) (regions s) (fun i => ⟨⟨PUnit.unit, q2 (q8.run i)⟩, q9 i⟩) q12 q13 :); (Transfer.doneBase q8.stage _ q14 :) :); (Transfer.discharge _ _ (HFinset
                                                  (owners s)) _ _ q7 q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q17 :)
                                                exact Transfer.doneClose _ _ q19))
def Owner.area (j : Owner s) : Region s := ({j} : Board s).area

@[simp] theorem mem_board {x : Store s} : x ∈ D.area ↔ x.owner ∈ D := by (suffices q0 : ∀ {s : Alphabet} {D : Finset (Alphabet.Owner s)} {x : Alphabet.Store s}, x ∈ {x | x.owner ∈ D} ↔ x.owner ∈ D from (by
                                                                             set_option backward.isDefEq.respectTransparency false in
                                                                             have q33 := fun (q15 : ShelfModel.Stage) => have q31 := (fun (q16 : ShelfModel.Sample → Alphabet) (q17 : Rep q15 s q16) => have q18 := (Transfer.Prog.models_push _
                                                                               (fun ρ => Alphabet) (fixed Alphabet) _ s _ q16 (@Transfer.Prog.models_empty q15) q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                               Alphabet.Owner ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (owners s) _ (fun i => Alphabet.Owner
                                                                               (q16 i)) (@Transfer.Prog.models_empty q15) q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q20 :); have q29 := (fun (q22 : Reidx q15)
                                                                               (q23 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner (q16 (q22.run i)))) (q24 : Rep q22.stage D q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                               Alphabet) (fixed Alphabet) _ s _ (fun i => q16 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q17 q22) :);
                                                                               have q26 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Owner ρ.2)) (HFinset (owners s)) _ D _ q23 q25 q24 :);
                                                                               have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Set (Alphabet.Store ρ.2)) _ _ q25 :); have q28 := (@Transfer.Prog.fits q22.stage
                                                                               ((ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner ρ.2)) (fun ρ => Set (Alphabet.Store ρ.1.2)) (fun ρ => {x | x.owner ∈ ρ.2}) (Transfer.Prog.push
                                                                               ((_ : PUnit.{1}) × Alphabet) (fun ρ => Finset (Alphabet.Owner ρ.2)) (HFinset (owners s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                                                               (fixed Alphabet) Transfer.Prog.empty s) D) (regions s) (fun i => ⟨⟨PUnit.unit, q16 (q22.run i)⟩, q23 i⟩) q26 q27 :); (Transfer.doneBase q22.stage _ q28 :) :);
                                                                               (Transfer.discharge _ _ (HFinset (owners s)) _ _ q21 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type 2) Alphabet) q31 :)
                                                                             have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _
                                                                               (fun ρ => Alphabet) (fixed Alphabet) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                               Alphabet.Owner ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (owners s) _ (fun i => Alphabet.Owner
                                                                               (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q6 :); have q50 := (fun (q8 : Reidx q1)
                                                                               (q9 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner (q2 (q8.run i)))) (q10 : Rep q8.stage D q9) => have q48 := (fun (q11 : Reidx q8.stage)
                                                                               (q12 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q8.run (q11.run i)))) (q13 : Rep q11.stage x q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                               Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q8.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q8) q11) :);
                                                                               have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ (@Transfer.Prog.models_push _ _ _ _ _ D _ _ q14 (@Rep.reidx _ _ _ D q9 q10 q11)) :);
                                                                               have q35 := (@Transfer.Prog.models_push q11.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store ρ.2)) (regions s)
                                                                               (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (Board.area D) (fun i => ⟨PUnit.unit, q2 (q8.run (q11.run i))⟩)
                                                                               (fun i => {x | x.owner ∈ q9 (q11.run i)}) q14 q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ x _ q12 q35 q13 :);
                                                                               have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.2)
                                                                               (stores s) _ x _ q12 q14 q13 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@Store.owner._proof_1 s x) _ q38 :); have q40 := (Transfer.Prog.models_push _
                                                                               (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (owners s) _ (fun i => Alphabet.Owner (q2 (q8.run (q11.run i)))) (@Transfer.Prog.models_empty q11.stage)
                                                                               (@Transfer.Prog.rep_readType _ _ _ _ _ q14) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset (owners s)) _ D _ (fun i => q9
                                                                               (q11.run i)) q40 (Rep.reidx q10 q11) :); have q42 := (@Transfer.Prog.models_push q11.stage ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) (fun ρ => ρ.1.2)
                                                                               (owners s) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) (HFinset (owners s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1)
                                                                               (GermKit.U.standard (Type 1)) Transfer.Prog.empty (owners s)) D) (Store.owner x) (fun i => ⟨⟨PUnit.unit, Alphabet.Owner (q2 (q8.run (q11.run i)))⟩, q9
                                                                               (q11.run i)⟩) (fun i => (q12 i).owner) q41 q39 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q42 :); have q46 := (fun
                                                                               (q44 : ShelfModel.Sample) => @q0 (q2 (q8.run (q11.run q44))) (q9 (q11.run q44)) (q12 q44) :); have q47 := (Transfer.finish _ _
                                                                               (Transfer.tr_iff _ _ _ _ q37 q43) q46 :); (Transfer.doneBase q11.stage _ q47 :) :); (Transfer.discharge _ _ (stores s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                               (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ s q2 q3 q8))) q48 :) :); (Transfer.discharge _ _
                                                                               (HFinset (owners s)) _ _ q7 q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q52 :)
                                                                             exact Transfer.doneClose _ _ q54); clear s D mem_board x; intro s D x); rfl
@[simp] theorem mem_owner {x : Store s} : x ∈ j.area ↔ x.owner = j := by simp [Owner.area]

theorem Owner.socket_in (j : Owner s) : j.socket.range ⊆ j.area := by
  intro x m
  obtain ⟨i,rfl⟩ := j.socket.mem_range.mp m
  simp

theorem Board.area_mono (l : D ≤ E) : D.area ⊆ E.area :=
  fun _ m => mem_board.mpr (l (mem_board.mp m))

theorem Owner.area_in (m : j ∈ D) : j.area ⊆ D.area :=
  Board.area_mono (only_iff.mpr m)

theorem Owner.socket_sub (m : j ∈ D) : j.socket.range ⊆ D.area :=
  fun _ v => area_in m (j.socket_in v)

theorem Board.area_miss (n : j ∉ D) : D.area ⊆ j.areaᶜ :=
  fun _ v => mem_compl.mpr fun w => n (mem_owner.mp w ▸ mem_board.mp v)

theorem Board.miss_socket (n : j ∉ D) : D.area ⊆ j.socket.rangeᶜ :=
  fun _ v => mem_compl.mpr fun w => mem_compl.mp (area_miss n v) (j.socket_in w)

theorem Owner.apart (n : i ≠ j) : i.socket.Apart j.socket :=
  fun _ v => Board.miss_socket (D := {i}) (by simp [Ne.symm n]) (i.socket_in v)

theorem Board.outside (D : Board s) : ∃ j : Owner s, j ∉ D := by
  have : ∃ j : Owner s, j.level = D.nextLevel := by
    (suffices q0 : ∀ {s : Alphabet} (D : Finset (Alphabet.Owner s)), ∃ (j : Alphabet.Owner s), j.level = Finset.sup D Alphabet.Owner.level + OfNat.ofNat (nat_lit 1) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (owners s) _
          (fun i => Alphabet.Owner (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q6 :); have q25 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Finset
          (Alphabet.Owner (q2 (q8.run i)))) (q10 : Rep q8.stage D q9) => have q20 := (fun (q11 : Owner s) (q12 : Reidx q8.stage) (q13 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q8.run (q12.run i)))) (q14 : Rep q12.stage q11 q13) =>
          have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q8.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q8) q12) :);
          have q16 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Owner ρ.2) (owners s) _ q11 _ q13 q15 q14 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@Owner.level._proof_1 s q11) _ q16 :);
          have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@nextLevel._proof_1 s D) _ (@Transfer.Prog.models_push _ _ _ _ _ D _ _ q15 (@Rep.reidx _ _ _ D q9 q10 q12)) :); (Transfer.tr_eq _ _ (Owner.level q11) (nextLevel D) _ _ q17 q18 :) :);
          have q21 := (@Transfer.tr_ex q8.stage (owners s) (fun i => Alphabet.Owner (q2 (q8.run i))) (fun j => Owner.level j = nextLevel D) (fun i j => j.level = Finset.sup (q9 i) Alphabet.Owner.level + 1)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ s q2 q3 q8))) q20 :); have q23 := (fun (q22 : ShelfModel.Sample) => @q0 (q2
          (q8.run q22)) (q9 q22) :); (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q21 q23) :) :); (Transfer.discharge _ _ (HFinset (owners s)) _ _ q7 q25 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q27 :)
        exact Transfer.doneClose _ _ q29); clear s outside D; intro s D); exact ⟨⟨0,_,0,Sum.inl 0⟩,rfl⟩
  obtain ⟨j,h⟩ := this
  exact ⟨j,fun m => (Board.level_lt m).ne h⟩

theorem Board.fresh (D : Board s) : ∃ i : Socket s, D.area ⊆ i.rangeᶜ := by
  obtain ⟨j,n⟩ := D.outside; exact ⟨_,Board.miss_socket n⟩

namespace Board

/-- Joint guard. -/
def jobs (D : Board s) : Guard s := splice D (opack Owner.job)

theorem mem_jobs {c} : c ∈ D.jobs ↔ ∃ j ∈ D, c ∈ Owner.job j := by
  (suffices q0 : ∀ {x4 : Alphabet}, ∀ {x5 : Finset (Alphabet.Owner x4)}, ∀ {x6 : Alphabet.Claim x4}, @Iff (@Membership.mem (Alphabet.Claim x4) (Finset (Alphabet.Claim x4)) _ (@Finset.biUnion (Alphabet.Owner x4) (Alphabet.Claim x4) _ x5 (fun
     (x : Alphabet.Owner x4) => @Alphabet.Guard.shift x4 x.time (@Alphabet.Op.load x4 (Alphabet.post (Alphabet.tick x.time) x.time) (@Alphabet.Message.job x4 (@Function.invFun (Alphabet.Message x4) (Alphabet.Fund x4) (Owner.readout._proof_1
     ⟨⟨PUnit.unit, x4⟩, x⟩) (DFunLike.coe (Alphabet.messageCode x4)) x.handle) (Alphabet.Owner.socket (Alphabet.Owner.tick x (-x.time))))))) x6) (@Exists (Alphabet.Owner x4) (fun (j : Alphabet.Owner x4) => @And (j ∈ x5) (@Membership.mem
     (Alphabet.Claim x4) (Finset (Alphabet.Claim x4)) _ (@Alphabet.Guard.shift x4 j.time (@Alphabet.Op.load x4 (Alphabet.post (Alphabet.tick j.time) j.time) (@Alphabet.Message.job x4 (@Function.invFun (Alphabet.Message x4)
     (Alphabet.Fund x4) (Owner.readout._proof_1 ⟨⟨PUnit.unit, x4⟩, j⟩) (DFunLike.coe (Alphabet.messageCode x4)) j.handle) (Alphabet.Owner.socket (Alphabet.Owner.tick j (-j.time)))))) x6))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := owners s
      let q15 := claims s
      let q19 := HFinset q15
      let q29 := fixed ℝ
      have q57 := @Guard.shift._proof_1 s
      have q117 := fun (q1 : ShelfModel.Stage) => have q115 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q4 _ (fun i =>
        Alphabet.Owner (q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q7 :); have q114 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner (q2
        (q9.run i)))) (q11 : Rep q9.stage D q10) => have q112 := (fun (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → Alphabet.Claim (q2 (q9.run (q12.run i)))) (q14 : Rep q12.stage c q13) => have q16 := (Transfer.Prog.models_push _
        (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q9) q12) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Alphabet.Claim ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q15 _ (fun i => Alphabet.Claim (q2 (q9.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) q17 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q4 _ (fun i => Alphabet.Owner (q2 (q9.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q15 _ (fun i => Alphabet.Claim (q2 (q9.run (q12.run i)))) q20 q17 :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset q4) _ D _ (fun i => q10 (q12.run i)) q21 (Rep.reidx q11 q12) :);
        have q58 : (∀ (q23 : Obj.El q4) (q24 : Reidx q12.stage) (q25 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q9.run (q12.run (q24.run i))))), Rep q24.stage (α := fun (i : ShelfModel.Sample) => Alphabet.Owner (q2 (q9.run (q12.run
          (q24.run i))))) q23 q25 → Rep q24.stage (α := fun (i : ShelfModel.Sample) => Alphabet.Guard (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) => Finset (Alphabet.Claim (ρ.fst (β := fun
          (x : (_ : PUnit.{1}) × Alphabet) => ℝ).snd (β := fun (x : PUnit.{1}) => Alphabet)))) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Alphabet) => ℝ) (Sigma.mk (β := fun (x : PUnit.{1}) => Alphabet) PUnit.unit (q2 (q9.run (q12.run
          (q24.run i))))) (q25 i).time) (Alphabet.Op.load (Alphabet.post (Alphabet.tick (q25 i).time) (q25 i).time) (Alphabet.Message.job (Function.invFun (DFunLike.coe (F := Alphabet.Message (q2 (q9.run (q12.run
          (q24.run i)))) ↪ Alphabet.Fund (q2 (q9.run (q12.run (q24.run i))))) (β := fun (a : Alphabet.Message (Sigma.snd (β := fun (x : PUnit.{1}) => Alphabet) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × Alphabet) => ℝ) (Sigma.mk (β := fun
          (x : (_ : PUnit.{1}) × Alphabet) => ℝ) (Sigma.mk (β := fun (x : PUnit.{1}) => Alphabet) PUnit.unit (q2 (q9.run (q12.run (q24.run i))))) (q25 i).time)))) => Alphabet.Fund (q2 (q9.run (q12.run (q24.run i))))) (Alphabet.messageCode
          (q2 (q9.run (q12.run (q24.run i)))))) (q25 i).handle) (Alphabet.Owner.socket (Alphabet.Owner.tick (q25 i) (-(q25 i).time)))))).1.1.2) (Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Claim ρ.1.2))
          (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Claim ρ.1.2)) => Alphabet.Guard ρ.1.1.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Claim ρ.1.2)) =>
          Alphabet.Guard.shift ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) => Finset (Alphabet.Claim ρ.1.2)) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun
          (ρ : (_ : PUnit.{1}) × Alphabet) => ℝ) q29 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (Owner.time q23)) (Op.load (post (clk (Owner.time q23)) (Owner.time q23))
          (Message.job (Owner.readout q23) (Owner.socket (Owner.tick q23 (-Owner.time q23)))))) q19 (q57 (Op.load (post (clk (Owner.time q23)) (Owner.time q23)) (Message.job (Owner.readout q23) (Owner.socket (Owner.tick q23
          (-Owner.time q23))))) (Owner.time q23))) fun (i : ShelfModel.Sample) => Alphabet.Guard.shift (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) => Finset (Alphabet.Claim (ρ.fst (β := fun
          (x : (_ : PUnit.{1}) × Alphabet) => ℝ).snd (β := fun (x : PUnit.{1}) => Alphabet)))) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Alphabet) => ℝ) (Sigma.mk (β := fun (x : PUnit.{1}) => Alphabet) PUnit.unit (q2 (q9.run (q12.run
          (q24.run i))))) (q25 i).time) (Alphabet.Op.load (Alphabet.post (Alphabet.tick (q25 i).time) (q25 i).time) (Alphabet.Message.job (Function.invFun (DFunLike.coe (F := Alphabet.Message (q2 (q9.run (q12.run
          (q24.run i)))) ↪ Alphabet.Fund (q2 (q9.run (q12.run (q24.run i))))) (β := fun (a : Alphabet.Message (Sigma.snd (β := fun (x : PUnit.{1}) => Alphabet) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × Alphabet) => ℝ) (Sigma.mk (β := fun
          (x : (_ : PUnit.{1}) × Alphabet) => ℝ) (Sigma.mk (β := fun (x : PUnit.{1}) => Alphabet) PUnit.unit (q2 (q9.run (q12.run (q24.run i))))) (q25 i).time)))) => Alphabet.Fund (q2 (q9.run (q12.run (q24.run i))))) (Alphabet.messageCode
          (q2 (q9.run (q12.run (q24.run i)))))) (q25 i).handle) (Alphabet.Owner.socket (Alphabet.Owner.tick (q25 i) (-(q25 i).time)))))).1.2 (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) => Finset (Alphabet.Claim (ρ.fst
          (β := fun (x : (_ : PUnit.{1}) × Alphabet) => ℝ).snd (β := fun (x : PUnit.{1}) => Alphabet)))) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Alphabet) => ℝ) (Sigma.mk (β := fun (x : PUnit.{1}) => Alphabet) PUnit.unit (q2 (q9.run
          (q12.run (q24.run i))))) (q25 i).time) (Alphabet.Op.load (Alphabet.post (Alphabet.tick (q25 i).time) (q25 i).time) (Alphabet.Message.job (Function.invFun (DFunLike.coe (F := Alphabet.Message (q2 (q9.run (q12.run
          (q24.run i)))) ↪ Alphabet.Fund (q2 (q9.run (q12.run (q24.run i))))) (β := fun (a : Alphabet.Message (Sigma.snd (β := fun (x : PUnit.{1}) => Alphabet) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × Alphabet) => ℝ) (Sigma.mk (β := fun
          (x : (_ : PUnit.{1}) × Alphabet) => ℝ) (Sigma.mk (β := fun (x : PUnit.{1}) => Alphabet) PUnit.unit (q2 (q9.run (q12.run (q24.run i))))) (q25 i).time)))) => Alphabet.Fund (q2 (q9.run (q12.run (q24.run i))))) (Alphabet.messageCode
          (q2 (q9.run (q12.run (q24.run i)))))) (q25 i).handle) (Alphabet.Owner.socket (Alphabet.Owner.tick (q25 i) (-(q25 i).time)))))).2) := (fun (q23 : Obj.El q4) (q24 : Reidx q12.stage) (q25 : (i : ShelfModel.Sample) → Alphabet.Owner
        (q2 (q9.run (q12.run (q24.run i))))) (q26 : Rep q24.stage q23 q25) => let q27 := (Owner.time q23 :); let q28 : (Op s) := (post (clk q27) q27 :); let q30 := (Owner.tick q23 (-q27) :); let q31 := (Owner.socket q30 :);
        let q32 := (Message.job (Owner.readout q23) q31 :); let q33 := (Op.load q28 q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q9.run (q12.run (q24.run i))))
        (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q24) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Owner ρ.2) q4 _ q23 _ q25 q34 q26 :);
        have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@Owner.time._proof_1 s q23) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ q27 _ (fun i => (q25 i).time) q34 q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _
        (@clk._proof_1 s q27) _ q37 :); have q39 := (@Transfer.Prog.models_push q24.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty s) (clk q27) (fun i => ⟨PUnit.unit, q2 (q9.run (q12.run (q24.run i)))⟩) (fun i => Alphabet.tick (q25 i).time) q34 q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ q27 _
        (fun i => (q25 i).time) q39 q36 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@post._proof_1 s (clk q27) q27) _ q40 :); have q42 := (@Transfer.Prog.models_push q24.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Op ρ.2)
        (ops s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) q28 (fun i => ⟨PUnit.unit, q2 (q9.run (q12.run (q24.run i)))⟩) (fun i => Alphabet.post (Alphabet.tick (q25 i).time)
        (q25 i).time) q34 q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@Owner.readout._proof_2 s q23) _ q35 :); have q44 := (@Transfer.Prog.models_push q24.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Message ρ.2)
        (messages s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (Owner.readout q23) (fun i => ⟨PUnit.unit, q2 (q9.run (q12.run (q24.run i)))⟩) (fun i => Function.invFun (DFunLike.coe
        (Alphabet.messageCode (q2 (q9.run (q12.run (q24.run i)))))) (q25 i).handle) q34 q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ q27 _ (fun i => (q25 i).time) (@Transfer.Prog.models_empty q24.stage) q36 :);
        have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg q27) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ (-q27) _ (fun i => -(q25 i).time) q35 q46 :);
        have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@Owner.tick._proof_1 s q23 (-q27)) _ q47 :); have q49 := (@Transfer.Prog.models_push q24.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner ρ.2) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) q30 (fun i => ⟨PUnit.unit, q2 (q9.run (q12.run (q24.run i)))⟩) (fun i => Alphabet.Owner.tick (q25 i) (-(q25 i).time)) q34 q48 :);
        have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@Owner.socket._proof_1 s q30) _ q49 :); have q51 := (@Transfer.Prog.models_push q24.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Message ρ.2) (fun ρ => Alphabet.Socket ρ.1.2)
        (sockets s) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Message ρ.2) (messages s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (Owner.readout q23)) q31 (fun i =>
        ⟨⟨PUnit.unit, q2 (q9.run (q12.run (q24.run i)))⟩, Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q9.run (q12.run (q24.run i)))))) (q25 i).handle⟩) (fun i => Alphabet.Owner.socket (Alphabet.Owner.tick (q25 i)
        (-(q25 i).time))) q44 q50 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@Message.job._proof_1 s (Owner.readout q23) q31) _ q51 :); have q53 := (@Transfer.Prog.models_push q24.stage
        ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Op ρ.2) (ops s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty s) q28) q32 (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q12.run (q24.run i)))⟩, Alphabet.post (Alphabet.tick (q25 i).time) (q25 i).time⟩) (fun i => Alphabet.Message.job (Function.invFun (DFunLike.coe
        (Alphabet.messageCode (q2 (q9.run (q12.run (q24.run i)))))) (q25 i).handle) (Alphabet.Owner.socket (Alphabet.Owner.tick (q25 i) (-(q25 i).time)))) q42 q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Op.load._proof_1 s q28 q32) _ q53 :); have q55 := (@Transfer.Prog.models_push q24.stage ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
        ℝ) q29 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) q27) q33 (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q12.run (q24.run i)))⟩, (q25 i).time⟩) (fun i => Alphabet.Op.load (Alphabet.post
        (Alphabet.tick (q25 i).time) (q25 i).time) (Alphabet.Message.job (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q9.run (q12.run (q24.run i)))))) (q25 i).handle) (Alphabet.Owner.socket (Alphabet.Owner.tick (q25 i)
        (-(q25 i).time))))) q37 q54 :); (Transfer.Prog.rep_read _ _ _ _ _ (@Guard.shift._proof_1 s q33 q27) _ q55 :) :); have q59 := (opack_rep q4 q19 Owner.job _ _ (fun i x => Alphabet.Guard.shift x.time (Alphabet.Op.load (Alphabet.post
        (Alphabet.tick x.time) x.time) (Alphabet.Message.job (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q9.run (q12.run i))))) x.handle) (Alphabet.Owner.socket (Alphabet.Owner.tick x (-x.time))))))
        (@Transfer.Prog.rep_readType _ _ _ _ _ q16) (@Transfer.Prog.rep_readType _ _ _ _ _ q18) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Finset ρ.1.2) (Arr q4 q19) _ (opack Owner.job) _ (fun i x =>
        Alphabet.Guard.shift x.time (Alphabet.Op.load (Alphabet.post (Alphabet.tick x.time) x.time) (Alphabet.Message.job (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q9.run (q12.run i))))) x.handle) (Alphabet.Owner.socket
        (Alphabet.Owner.tick x (-x.time)))))) q22 q59 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@splice._proof_1 q4 q15 D (opack Owner.job)) _ q60 :); have q62 := (@Transfer.Prog.models_push q12.stage ((_ : PUnit.{1}) × Type 1)
        (fun ρ => Finset ρ.2) q19 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q15) (jobs D) (fun i => ⟨PUnit.unit, Alphabet.Claim (q2 (q9.run (q12.run i)))⟩) (fun i => Finset.biUnion
        (q10 (q12.run i)) fun x => Alphabet.Guard.shift x.time (Alphabet.Op.load (Alphabet.post (Alphabet.tick x.time) x.time) (Alphabet.Message.job (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q9.run (q12.run i))))) x.handle)
        (Alphabet.Owner.socket (Alphabet.Owner.tick x (-x.time)))))) q18 q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q15 _ c _ q13 q62 q14 :); have q64 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q63 :);
        have q106 : (∀ (q65 : Obj.El q4) (q66 : Reidx q12.stage) (q67 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q9.run (q12.run (q66.run i))))), Rep q66.stage (α := fun (i : ShelfModel.Sample) => Alphabet.Owner (q2 (q9.run (q12.run
          (q66.run i))))) q65 q67 → Transfer.Tr q66.stage (Transfer.Prog.readProp ((ρ : (ρ : (_ : Unit) × Type 1) × Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))) × ρ.fst (β := fun (ρ : (_ : Unit) × Type 1) => Finset (ρ.snd (β := fun
          (ρ : Unit) => Type 1))).snd (β := fun (ρ : Unit) => Type 1)) (fun (ρ : (ρ : (ρ : (_ : Unit) × Type 1) × Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))) × ρ.fst (β := fun (ρ : (_ : Unit) × Type 1) => Finset (ρ.snd (β := fun
          (ρ : Unit) => Type 1))).snd (β := fun (ρ : Unit) => Type 1)) => ρ.snd (β := fun (ρ : (ρ : (_ : Unit) × Type 1) × Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type 1) => Finset (ρ.snd
          (β := fun (ρ : Unit) => Type 1))).snd (β := fun (ρ : Unit) => Type 1)) ∈ ρ.fst (β := fun (ρ : (ρ : (_ : Unit) × Type 1) × Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type 1) => Finset
          (ρ.snd (β := fun (ρ : Unit) => Type 1))).snd (β := fun (ρ : Unit) => Type 1)).snd (β := fun (ρ : (_ : Unit) × Type 1) => Finset (ρ.snd (β := fun (ρ : Unit) => Type 1)))) (Transfer.Prog.push ((ρ : (_ : Unit) × Type 1) × Finset
          (ρ.snd (β := fun (ρ : Unit) => Type 1))) (fun (ρ : (ρ : (_ : Unit) × Type 1) × Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type 1) => Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))).snd
          (β := fun (ρ : Unit) => Type 1)) q4 (Transfer.Prog.push ((_ : Unit) × Type 1) (fun (ρ : (_ : Unit) × Type 1) => Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))) (HFinset q4) (Transfer.Prog.push Unit (fun (ρ : Unit) => Type 1)
          (GermKit.U.standard (Type 1)) Transfer.Prog.empty q4) D) q65) ∧ Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type 1) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))) × ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type 1) =>
          Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))).snd (β := fun (x : PUnit.{1}) => Type 1)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type 1) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))) × ρ.fst (β := fun
          (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))).snd (β := fun (x : PUnit.{1}) => Type 1)) => ρ.snd (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type 1) × Finset (ρ.snd (β := fun (x : PUnit.{1}) =>
          Type 1))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))).snd (β := fun (x : PUnit.{1}) => Type 1)) ∈ ρ.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type 1) × Finset (ρ.snd
          (β := fun (x : PUnit.{1}) => Type 1))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))).snd (β := fun (x : PUnit.{1}) => Type 1)).snd (β := fun
          (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1)))) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type 1) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))) (fun
          (ρ : (ρ : (_ : PUnit.{1}) × Type 1) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))).snd (β := fun (x : PUnit.{1}) =>
          Type 1)) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) (fun (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))) q19 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type 1)
          (GermKit.U.standard (Type 1)) Transfer.Prog.empty q15) (Owner.job q65)) c)) fun (i : ShelfModel.Sample) => Membership.mem (α := Sigma.snd (β := fun (ρ : Unit) => Type 1) (Sigma.fst (β := fun (ρ : (_ : Unit) × Type 1) => Finset
          (ρ.snd (β := fun (ρ : Unit) => Type 1))) (Sigma.fst (β := fun (ρ : (ρ : (_ : Unit) × Type 1) × Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type 1) => Finset (ρ.snd (β := fun (ρ : Unit) =>
          Type 1))).snd (β := fun (ρ : Unit) => Type 1)) (Sigma.mk (β := fun (ρ : (ρ : (_ : Unit) × Type 1) × Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type 1) => Finset (ρ.snd (β := fun
          (ρ : Unit) => Type 1))).snd (β := fun (ρ : Unit) => Type 1)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type 1) => Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))) (Sigma.mk (β := fun (ρ : Unit) => Type 1) () (Alphabet.Owner (q2 (q9.run
          (q12.run (q66.run i)))))) (q10 (q12.run (q66.run i)))) (q67 i))))) (γ := Finset (Sigma.snd (β := fun (ρ : Unit) => Type 1) (Sigma.fst (β := fun (ρ : (_ : Unit) × Type 1) => Finset (ρ.snd (β := fun (ρ : Unit) => Type 1)))
          (Sigma.fst (β := fun (ρ : (ρ : (_ : Unit) × Type 1) × Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type 1) => Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))).snd (β := fun (ρ : Unit) =>
          Type 1)) (Sigma.mk (β := fun (ρ : (ρ : (_ : Unit) × Type 1) × Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type 1) => Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))).snd (β := fun
          (ρ : Unit) => Type 1)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type 1) => Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))) (Sigma.mk (β := fun (ρ : Unit) => Type 1) () (Alphabet.Owner (q2 (q9.run (q12.run (q66.run i)))))) (q10
          (q12.run (q66.run i)))) (q67 i)))))) (Sigma.snd (β := fun (ρ : (_ : Unit) × Type 1) => Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))) (Sigma.fst (β := fun (ρ : (ρ : (_ : Unit) × Type 1) × Finset (ρ.snd (β := fun (ρ : Unit) =>
          Type 1))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type 1) => Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))).snd (β := fun (ρ : Unit) => Type 1)) (Sigma.mk (β := fun (ρ : (ρ : (_ : Unit) × Type 1) × Finset (ρ.snd (β := fun
          (ρ : Unit) => Type 1))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type 1) => Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))).snd (β := fun (ρ : Unit) => Type 1)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type 1) => Finset (ρ.snd (β := fun
          (ρ : Unit) => Type 1))) (Sigma.mk (β := fun (ρ : Unit) => Type 1) () (Alphabet.Owner (q2 (q9.run (q12.run (q66.run i)))))) (q10 (q12.run (q66.run i)))) (q67 i))) : Finset (Sigma.snd (β := fun (ρ : Unit) => Type 1) (Sigma.fst
          (β := fun (ρ : (_ : Unit) × Type 1) => Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))) (Sigma.fst (β := fun (ρ : (ρ : (_ : Unit) × Type 1) × Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))) => ρ.fst (β := fun
          (ρ : (_ : Unit) × Type 1) => Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))).snd (β := fun (ρ : Unit) => Type 1)) (Sigma.mk (β := fun (ρ : (ρ : (_ : Unit) × Type 1) × Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))) => ρ.fst
          (β := fun (ρ : (_ : Unit) × Type 1) => Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))).snd (β := fun (ρ : Unit) => Type 1)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type 1) => Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))) (Sigma.mk
          (β := fun (ρ : Unit) => Type 1) () (Alphabet.Owner (q2 (q9.run (q12.run (q66.run i)))))) (q10 (q12.run (q66.run i)))) (q67 i)))))) (Sigma.snd (β := fun (ρ : (ρ : (_ : Unit) × Type 1) × Finset (ρ.snd (β := fun (ρ : Unit) =>
          Type 1))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type 1) => Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))).snd (β := fun (ρ : Unit) => Type 1)) (Sigma.mk (β := fun (ρ : (ρ : (_ : Unit) × Type 1) × Finset (ρ.snd (β := fun
          (ρ : Unit) => Type 1))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type 1) => Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))).snd (β := fun (ρ : Unit) => Type 1)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type 1) => Finset (ρ.snd (β := fun
          (ρ : Unit) => Type 1))) (Sigma.mk (β := fun (ρ : Unit) => Type 1) () (Alphabet.Owner (q2 (q9.run (q12.run (q66.run i)))))) (q10 (q12.run (q66.run i)))) (q67 i)) : Sigma.snd (β := fun (ρ : Unit) => Type 1) (Sigma.fst (β := fun
          (ρ : (_ : Unit) × Type 1) => Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))) (Sigma.fst (β := fun (ρ : (ρ : (_ : Unit) × Type 1) × Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type 1) =>
          Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))).snd (β := fun (ρ : Unit) => Type 1)) (Sigma.mk (β := fun (ρ : (ρ : (_ : Unit) × Type 1) × Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))) => ρ.fst (β := fun
          (ρ : (_ : Unit) × Type 1) => Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))).snd (β := fun (ρ : Unit) => Type 1)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type 1) => Finset (ρ.snd (β := fun (ρ : Unit) => Type 1))) (Sigma.mk (β := fun
          (ρ : Unit) => Type 1) () (Alphabet.Owner (q2 (q9.run (q12.run (q66.run i)))))) (q10 (q12.run (q66.run i)))) (q67 i))))) ∧ Membership.mem (α := Sigma.snd (β := fun (x : PUnit.{1}) => Type 1) (Sigma.fst (β := fun
          (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))) (Sigma.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type 1) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))) => ρ.fst (β := fun
          (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))).snd (β := fun (x : PUnit.{1}) => Type 1)) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type 1) × Finset (ρ.snd (β := fun (x : PUnit.{1}) =>
          Type 1))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))).snd (β := fun (x : PUnit.{1}) => Type 1)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd
          (β := fun (x : PUnit.{1}) => Type 1))) (Sigma.mk (β := fun (x : PUnit.{1}) => Type 1) PUnit.unit (Alphabet.Claim (q2 (q9.run (q12.run (q66.run i)))))) (Alphabet.Guard.shift (q67 i).time (Alphabet.Op.load (Alphabet.post
          (Alphabet.tick (q67 i).time) (q67 i).time) (Alphabet.Message.job (Function.invFun (DFunLike.coe (F := Alphabet.Message (q2 (q9.run (q12.run (q66.run i)))) ↪ Alphabet.Fund (q2 (q9.run (q12.run (q66.run i))))) (β := fun
          (a : Alphabet.Message (q2 (q9.run (q12.run (q66.run i))))) => Alphabet.Fund (q2 (q9.run (q12.run (q66.run i))))) (Alphabet.messageCode (q2 (q9.run (q12.run (q66.run i)))))) (q67 i).handle) (Alphabet.Owner.socket
          (Alphabet.Owner.tick (q67 i) (-(q67 i).time))))))) (q13 (q66.run i)))))) (γ := Finset (Sigma.snd (β := fun (x : PUnit.{1}) => Type 1) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd (β := fun
          (x : PUnit.{1}) => Type 1))) (Sigma.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type 1) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd (β := fun
          (x : PUnit.{1}) => Type 1))).snd (β := fun (x : PUnit.{1}) => Type 1)) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type 1) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))) => ρ.fst (β := fun
          (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))).snd (β := fun (x : PUnit.{1}) => Type 1)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd (β := fun (x : PUnit.{1}) =>
          Type 1))) (Sigma.mk (β := fun (x : PUnit.{1}) => Type 1) PUnit.unit (Alphabet.Claim (q2 (q9.run (q12.run (q66.run i)))))) (Alphabet.Guard.shift (q67 i).time (Alphabet.Op.load (Alphabet.post (Alphabet.tick (q67 i).time)
          (q67 i).time) (Alphabet.Message.job (Function.invFun (DFunLike.coe (F := Alphabet.Message (q2 (q9.run (q12.run (q66.run i)))) ↪ Alphabet.Fund (q2 (q9.run (q12.run (q66.run i))))) (β := fun (a : Alphabet.Message (q2 (q9.run
          (q12.run (q66.run i))))) => Alphabet.Fund (q2 (q9.run (q12.run (q66.run i))))) (Alphabet.messageCode (q2 (q9.run (q12.run (q66.run i)))))) (q67 i).handle) (Alphabet.Owner.socket (Alphabet.Owner.tick (q67 i) (-(q67 i).time)))))))
          (q13 (q66.run i))))))) (Sigma.snd (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))) (Sigma.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type 1) × Finset (ρ.snd (β := fun
          (x : PUnit.{1}) => Type 1))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))).snd (β := fun (x : PUnit.{1}) => Type 1)) (Sigma.mk (β := fun
          (ρ : (ρ : (_ : PUnit.{1}) × Type 1) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))).snd (β := fun (x : PUnit.{1}) =>
          Type 1)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))) (Sigma.mk (β := fun (x : PUnit.{1}) => Type 1) PUnit.unit (Alphabet.Claim (q2 (q9.run (q12.run (q66.run i))))))
          (Alphabet.Guard.shift (q67 i).time (Alphabet.Op.load (Alphabet.post (Alphabet.tick (q67 i).time) (q67 i).time) (Alphabet.Message.job (Function.invFun (DFunLike.coe (F := Alphabet.Message (q2 (q9.run (q12.run
          (q66.run i)))) ↪ Alphabet.Fund (q2 (q9.run (q12.run (q66.run i))))) (β := fun (a : Alphabet.Message (q2 (q9.run (q12.run (q66.run i))))) => Alphabet.Fund (q2 (q9.run (q12.run (q66.run i))))) (Alphabet.messageCode (q2 (q9.run
          (q12.run (q66.run i)))))) (q67 i).handle) (Alphabet.Owner.socket (Alphabet.Owner.tick (q67 i) (-(q67 i).time))))))) (q13 (q66.run i)))) : Finset (Sigma.snd (β := fun (x : PUnit.{1}) => Type 1) (Sigma.fst (β := fun
          (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))) (Sigma.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type 1) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))) => ρ.fst (β := fun
          (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))).snd (β := fun (x : PUnit.{1}) => Type 1)) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type 1) × Finset (ρ.snd (β := fun (x : PUnit.{1}) =>
          Type 1))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))).snd (β := fun (x : PUnit.{1}) => Type 1)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd
          (β := fun (x : PUnit.{1}) => Type 1))) (Sigma.mk (β := fun (x : PUnit.{1}) => Type 1) PUnit.unit (Alphabet.Claim (q2 (q9.run (q12.run (q66.run i)))))) (Alphabet.Guard.shift (q67 i).time (Alphabet.Op.load (Alphabet.post
          (Alphabet.tick (q67 i).time) (q67 i).time) (Alphabet.Message.job (Function.invFun (DFunLike.coe (F := Alphabet.Message (q2 (q9.run (q12.run (q66.run i)))) ↪ Alphabet.Fund (q2 (q9.run (q12.run (q66.run i))))) (β := fun
          (a : Alphabet.Message (q2 (q9.run (q12.run (q66.run i))))) => Alphabet.Fund (q2 (q9.run (q12.run (q66.run i))))) (Alphabet.messageCode (q2 (q9.run (q12.run (q66.run i)))))) (q67 i).handle) (Alphabet.Owner.socket
          (Alphabet.Owner.tick (q67 i) (-(q67 i).time))))))) (q13 (q66.run i))))))) (Sigma.snd (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type 1) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))) => ρ.fst (β := fun
          (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))).snd (β := fun (x : PUnit.{1}) => Type 1)) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type 1) × Finset (ρ.snd (β := fun (x : PUnit.{1}) =>
          Type 1))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))).snd (β := fun (x : PUnit.{1}) => Type 1)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd
          (β := fun (x : PUnit.{1}) => Type 1))) (Sigma.mk (β := fun (x : PUnit.{1}) => Type 1) PUnit.unit (Alphabet.Claim (q2 (q9.run (q12.run (q66.run i)))))) (Alphabet.Guard.shift (q67 i).time (Alphabet.Op.load (Alphabet.post
          (Alphabet.tick (q67 i).time) (q67 i).time) (Alphabet.Message.job (Function.invFun (DFunLike.coe (F := Alphabet.Message (q2 (q9.run (q12.run (q66.run i)))) ↪ Alphabet.Fund (q2 (q9.run (q12.run (q66.run i))))) (β := fun
          (a : Alphabet.Message (q2 (q9.run (q12.run (q66.run i))))) => Alphabet.Fund (q2 (q9.run (q12.run (q66.run i))))) (Alphabet.messageCode (q2 (q9.run (q12.run (q66.run i)))))) (q67 i).handle) (Alphabet.Owner.socket
          (Alphabet.Owner.tick (q67 i) (-(q67 i).time))))))) (q13 (q66.run i))) : Sigma.snd (β := fun (x : PUnit.{1}) => Type 1) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1)))
          (Sigma.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type 1) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))).snd
          (β := fun (x : PUnit.{1}) => Type 1)) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type 1) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd (β := fun
          (x : PUnit.{1}) => Type 1))).snd (β := fun (x : PUnit.{1}) => Type 1)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type 1))) (Sigma.mk (β := fun (x : PUnit.{1}) =>
          Type 1) PUnit.unit (Alphabet.Claim (q2 (q9.run (q12.run (q66.run i)))))) (Alphabet.Guard.shift (q67 i).time (Alphabet.Op.load (Alphabet.post (Alphabet.tick (q67 i).time) (q67 i).time) (Alphabet.Message.job (Function.invFun
          (DFunLike.coe (F := Alphabet.Message (q2 (q9.run (q12.run (q66.run i)))) ↪ Alphabet.Fund (q2 (q9.run (q12.run (q66.run i))))) (β := fun (a : Alphabet.Message (q2 (q9.run (q12.run (q66.run i))))) => Alphabet.Fund (q2 (q9.run
          (q12.run (q66.run i))))) (Alphabet.messageCode (q2 (q9.run (q12.run (q66.run i)))))) (q67 i).handle) (Alphabet.Owner.socket (Alphabet.Owner.tick (q67 i) (-(q67 i).time))))))) (q13 (q66.run i))))))) := (fun (q65 : Obj.El q4)
        (q66 : Reidx q12.stage) (q67 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q9.run (q12.run (q66.run i))))) (q68 : Rep q66.stage q65 q67) => have q69 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard
        (Type 1)) _ q4 _ (fun i => Alphabet.Owner (q2 (q9.run (q12.run (q66.run i))))) (@Transfer.Prog.models_empty q66.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _
        (@Transfer.Prog.models_empty q66.stage) (@Rep.reidx _ _ _ s _ (Rep.reidx (Rep.reidx q3 q9) q12) q66))) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset q4) _ D _ (fun i => q10 (q12.run (q66.run i))) q69
        (@Rep.reidx _ _ _ D _ (Rep.reidx q11 q12) q66) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q4 _ q65 _ q67 q70 q68 :); have q72 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q71 :);
        have q73 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q15 _ (fun i => Alphabet.Claim (q2 (q9.run (q12.run (q66.run i))))) (@Transfer.Prog.models_empty q66.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q66.stage) (@Rep.reidx _ _ _ s _ (Rep.reidx (Rep.reidx q3 q9) q12) q66))) :); let q74 := (Owner.time q65 :);
        let q75 : (Op s) := (post (clk q74) q74 :); let q76 := (Owner.tick q65 (-q74) :); let q77 := (Owner.socket q76 :); let q78 := (Message.job (Owner.readout q65) q77 :); let q79 := (Op.load q75 q78 :);
        have q80 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q9.run (q12.run (q66.run i)))) (@Transfer.Prog.models_empty q66.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q66) :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Owner ρ.2) q4 _ q65 _ q67 q80 q68 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@Owner.time._proof_1 s q65) _ q81 :); have q83 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q29 _ q74 _ (fun i => (q67 i).time) q80 q82 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (@clk._proof_1 s q74) _ q83 :); have q85 := (@Transfer.Prog.models_push q66.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
        Alphabet.Socket ρ.2) (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (clk q74) (fun i => ⟨PUnit.unit, q2 (q9.run (q12.run (q66.run i)))⟩) (fun i => Alphabet.tick
        (q67 i).time) q80 q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ q74 _ (fun i => (q67 i).time) q85 q82 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@post._proof_1 s (clk q74) q74) _ q86 :);
        have q88 := (@Transfer.Prog.models_push q66.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Op ρ.2) (ops s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) q75 (fun i =>
        ⟨PUnit.unit, q2 (q9.run (q12.run (q66.run i)))⟩) (fun i => Alphabet.post (Alphabet.tick (q67 i).time) (q67 i).time) q80 q87 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@Owner.readout._proof_2 s q65) _ q81 :);
        have q90 := (@Transfer.Prog.models_push q66.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Message ρ.2) (messages s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s)
        (Owner.readout q65) (fun i => ⟨PUnit.unit, q2 (q9.run (q12.run (q66.run i)))⟩) (fun i => Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q9.run (q12.run (q66.run i)))))) (q67 i).handle) q80 q89 :);
        have q91 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ q74 _ (fun i => (q67 i).time) (@Transfer.Prog.models_empty q66.stage) q82 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instNegHy._proof_1 ℝ Real.instNeg q74) _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q29 _ (-q74) _ (fun i => -(q67 i).time) q81 q92 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (@Owner.tick._proof_1 s q65
        (-q74)) _ q93 :); have q95 := (@Transfer.Prog.models_push q66.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner ρ.2) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) q76
        (fun i => ⟨PUnit.unit, q2 (q9.run (q12.run (q66.run i)))⟩) (fun i => Alphabet.Owner.tick (q67 i) (-(q67 i).time)) q80 q94 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (@Owner.socket._proof_1 s q76) _ q95 :);
        have q97 := (@Transfer.Prog.models_push q66.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Message ρ.2) (fun ρ => Alphabet.Socket ρ.1.2) (sockets s) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
        Alphabet.Message ρ.2) (messages s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (Owner.readout q65)) q77 (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q12.run (q66.run i)))⟩, Function.invFun
        (DFunLike.coe (Alphabet.messageCode (q2 (q9.run (q12.run (q66.run i)))))) (q67 i).handle⟩) (fun i => Alphabet.Owner.socket (Alphabet.Owner.tick (q67 i) (-(q67 i).time))) q90 q96 :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Message.job._proof_1 s (Owner.readout q65) q77) _ q97 :); have q99 := (@Transfer.Prog.models_push q66.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q19 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Op ρ.2) (ops s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) q75) q78 (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q12.run
        (q66.run i)))⟩, Alphabet.post (Alphabet.tick (q67 i).time) (q67 i).time⟩) (fun i => Alphabet.Message.job (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q9.run (q12.run (q66.run i)))))) (q67 i).handle)
        (Alphabet.Owner.socket (Alphabet.Owner.tick (q67 i) (-(q67 i).time)))) q88 q98 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@Op.load._proof_1 s q75 q78) _ q99 :); have q101 := (@Transfer.Prog.models_push q66.stage
        ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) q29 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty s) q74) q79 (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q12.run (q66.run i)))⟩, (q67 i).time⟩) (fun i => Alphabet.Op.load (Alphabet.post (Alphabet.tick (q67 i).time) (q67 i).time) (Alphabet.Message.job
        (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q9.run (q12.run (q66.run i)))))) (q67 i).handle) (Alphabet.Owner.socket (Alphabet.Owner.tick (q67 i) (-(q67 i).time))))) q83 q100 :);
        have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@Guard.shift._proof_1 s q79 q74) _ q101 :); have q103 := (@Transfer.Prog.models_push q66.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q19
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q15) (Owner.job q65) (fun i => ⟨PUnit.unit, Alphabet.Claim (q2 (q9.run (q12.run (q66.run i))))⟩) (fun i => Alphabet.Guard.shift
        (q67 i).time (Alphabet.Op.load (Alphabet.post (Alphabet.tick (q67 i).time) (q67 i).time) (Alphabet.Message.job (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q9.run (q12.run (q66.run i)))))) (q67 i).handle)
        (Alphabet.Owner.socket (Alphabet.Owner.tick (q67 i) (-(q67 i).time)))))) q73 q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q15 _ c _ (fun i => q13 (q66.run i)) q103 (Rep.reidx q14 q66) :);
        have q105 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q104 :); (Transfer.tr_and _ _ _ _ q72 q105 :) :); have q107 := (@Transfer.tr_ex q12.stage q4 (fun i => Alphabet.Owner (q2 (q9.run (q12.run i)))) (fun j =>
        j ∈ D ∧ c ∈ Owner.job j) (fun i j => j ∈ q10 (q12.run i) ∧ q13 i ∈ Alphabet.Guard.shift j.time (Alphabet.Op.load (Alphabet.post (Alphabet.tick j.time) j.time) (Alphabet.Message.job (Function.invFun (DFunLike.coe
        (Alphabet.messageCode (q2 (q9.run (q12.run i))))) j.handle) (Alphabet.Owner.socket (Alphabet.Owner.tick j (-j.time)))))) (@Transfer.Prog.rep_readType _ _ _ _ _ q16) q106 :); have q110 := (fun (q108 : ShelfModel.Sample) => @q0 (q2
        (q9.run (q12.run q108))) (q10 (q12.run q108)) (q13 q108) :); have q111 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q64 q107) q110 :); (Transfer.doneBase q12.stage _ q111 :) :); (Transfer.discharge _ _ q15 _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ s q2 q3 q9))) q112 :) :); (Transfer.discharge _ _ (HFinset q4) _ _ q8 q114 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q115 :)
      exact Transfer.doneClose _ _ q117); clear s D mem_jobs c; intro s D c); exact Finset.mem_biUnion

@[simp] theorem jobs_bot : (⊥ : Board s).jobs = ⊥ := splice_bot _
@[simp] theorem jobs_only (j : Owner s) : ({j} : Board s).jobs = j.job := by
  apply HFinset.ext; simp [mem_jobs]
@[simp] theorem jobs_sup (D E : Board s) : (D ⊔ E).jobs = D.jobs ⊔ E.jobs := splice_sup ..

theorem jobs_mono (l : D ≤ E) : D.jobs ≤ E.jobs := splice_mono l
theorem le_jobs (m : j ∈ D) : j.job ≤ D.jobs := by
  rw [← jobs_only]; exact jobs_mono (only_iff.mpr m)

/-- Closed under parents. -/
def Closed (D : Board s) :=
  ∀ j : Owner s, j ∈ D → j.parents ≤ D

theorem closed_bot : Closed (⊥ : Board s) := by simp [Closed]

theorem Closed.sup (hD : D.Closed) (hE : E.Closed) : (D ⊔ E).Closed :=
  fun j m => (mem_sup.mp m).elim (fun v => (hD j v).trans le_sup_left)
    (fun v => (hE j v).trans le_sup_right)

theorem closed_splice {I : NSA.Obj} (t : HFinset I) (f : I ⟶ᵢ HFinset (owners s))
    (h : ∀ i ∈ t, Closed (f i)) : Closed (splice t f) := by
  intro j m
  obtain ⟨k,v,w⟩ := mem_splice.mp m
  exact (h k v j w).trans (le_splice f v)

end Board

def Owner.cluster (j : Owner s) := j.parents ⊔ ({j} : Board s)

theorem Owner.self (j : Owner s) : j ∈ j.cluster := by simp [cluster]
theorem Board.Closed.sub (h : D.Closed) (m : j ∈ D) : j.cluster ≤ D :=
  sup_le (h _ m) (only_iff.mpr m)

theorem Owner.closed (h : j.parents.Closed) : j.cluster.Closed := by
  intro i m
  rcases mem_sup.mp m with v|v
  · exact (h _ v).trans le_sup_left
  · obtain rfl : i = j := by simpa using v
    exact le_sup_left

/-- Private part of job, setting the other variables to zero. -/
def Owner.localJob (j : Owner s) : Guard s := cut j.area ▷ j.job
