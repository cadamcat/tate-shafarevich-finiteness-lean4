-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Rich.Space
public import OAI.NumberTheory.EllipticRank.Oracle.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
variable {G : Scale} {I J : Obj}

def Penalty (f : I → G.R) := Reward (fun i => - f i)
def TwoWay (f : I → G.R) := Reward f ∧ Penalty f

section
variable (α : I → Type u) {S : Space} [∀ i, Law (α i) S] {U : RSpace} [∀ i, RLaw (α i) U]

/-- Richly cover by a fixed nonempty token. -/
structure TokenRack where
  T : Obj.{3}
  ne : Nonempty T
  get : ∀ i, T → α i
  rich {J : Obj.{3}} (f : J → I) (t : J → T) :
    IsInternal f → IsInternal t → Richly (fun j => get (f j) (t j))
  surj (i) : Function.Surjective (get i)

/-- Enough for certain optimization tasks; see Rich.Optimization. -/
def Stocked := Nonempty (TokenRack α)

/-- Richly presentation (also surjective on rich families). -/
structure TokenMint extends TokenRack α where
  lift {J : Obj.{3}} (f : J → I) (x : ∀ j, α (f j)) :
    IsInternal f → Richly x → ∃ t : J → T, IsInternal t ∧ x = fun j => get (f j) (t j)

/-- Stronger — can also get trajectories; see Rich.Path. -/
def Minted := Nonempty (TokenMint α)

variable {α}

theorem Minted.stocked (h : Minted α) : Stocked α := h.map TokenMint.toTokenRack

def TokenRack.pull (h : TokenRack α) (f : J → I) (hf : IsInternal f) :
    TokenRack (fun j => α (f j)) where
  T := h.T
  ne := h.ne
  get j := h.get (f j)
  rich _ t hg ht := h.rich _ t (IsInternal.comp hf hg) ht
  surj _ := h.surj _

theorem Stocked.pull (h : Stocked α) (f : J → I) (hf : IsInternal f) :
    Stocked (fun j => α (f j)) := Nonempty.map (fun q => q.pull f hf) h

def TokenMint.pull (h : TokenMint α) (f : J → I) (hf : IsInternal f) :
    TokenMint (fun j => α (f j)) where
  toTokenRack := h.toTokenRack.pull f hf
  lift _ x hg := h.lift _ x (IsInternal.comp hf hg)

theorem Minted.pull (h : Minted α) (f : J → I) (hf : IsInternal f) :
    Minted (fun j => α (f j)) := Nonempty.map (fun q => q.pull f hf) h

theorem Minted.of_probe [Testable I] (h : ∀ (P : Probe) (r : P ⟶ᵢ I),
    Minted (fun i => α (r i))) : Minted α := by
  obtain ⟨P,r,s,e⟩ := Testable.exists_retract (A := I)
  exact Eq.mp (congrArg (fun g : I → I => Minted (fun i => α (g i))) (funext e))
    ((h P r).pull (hf := by (set_option backward.isDefEq.respectTransparency false in
                  have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2
                    (@Transfer.Prog.models_empty q1) q3 :); have q41 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 P.obj q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                    (Type 3)) _ P.obj _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q40 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i))
                    (q11 : Rep q9.stage s q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                    have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                    ρ.1.2 → ρ.2) _ _ q13 :); have q34 := (fun (q15 : Obj.El (Arr I P.obj)) (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run i)) → q4 (q9.run (q16.run i))) (q18 : Rep q16.stage q15 q17) =>
                    have q32 := (fun (q19 : Obj.El I) (q20 : Reidx q16.stage) (q21 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run (q20.run i)))) (q22 : Rep q20.stage q19 q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                    (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q9.run (q16.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q20) :); have q24 := (Transfer.Prog.models_push _
                    (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q4 (q9.run (q16.run (q20.run i)))) q23 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q16) q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                    ρ.1.2 → ρ.2) (Arr I P.obj) _ s _ (fun i => q10 (q16.run (q20.run i))) q24 (Rep.reidx (Rep.reidx q11 q16) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q19 _ q21 q25 q22 :);
                    have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I P.obj s q19) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I P.obj) _ q15 _ (fun i => q17 (q20.run i)) q24
                    (@Rep.reidx _ _ _ q15 q17 q18 q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q19 _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I P.obj q15 q19) _ q29 :);
                    (Transfer.tr_eq _ _ (ieval s q19) (ieval q15 q19) _ _ q27 q30 :) :); (Transfer.tr_all _ _ (fun i => ieval s i = ieval q15 i) (fun i i_1 => q10 (q16.run i) i_1 = q17 i i_1) (Rep.reidx (Rep.reidx q3 q9) q16) q32 :) :);
                    have q35 := (@Transfer.tr_ex q9.stage (Arr I P.obj) (fun i => q2 (q9.run i) → q4 (q9.run i)) (fun g => ∀ (i : Obj.El I), ieval s i = ieval g i) (fun i g => ∀ (i_1 : q2 (q9.run i)), q10 i i_1 = g i_1) q14 q34 :);
                    have q38 := (fun (q36 : ShelfModel.Sample) => @AutoInt.solve (q2 (q9.run q36)) (q4 (q9.run q36)) (q10 q36) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q35 q38) :) :); (Transfer.discharge _ _
                    (Arr I P.obj) _ _ q8 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q43 :)
                  exact AutoInt.of_spec (Transfer.doneClose _ _ q45))) s)

end
end OAI.NumberTheory.RankCircuits.NSA
