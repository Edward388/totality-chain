/-
  lib/acc/AccSeedPar.lean — T46 shared library, P vs NP cell 5' (round 34, step (c') of the conversion Conv): the layers
  of many seeds placed side by side (Beigel–Tarui, end of the proof of Lemma 2.5). Seed σ < S has its own layers
  f σ (AccFoldGen.LayG); gate g of seed σ at a level gets number σ·W + g (all gate numbers and variables below W), its
  polynomial is renamed the same way, and the point is read back by quotient and remainder. If every seed's layers read
  their values (AccFoldGen.Reads) with the common moduli of the shape, the side-by-side layers read the side-by-side
  values, so one fold (foldG_value) carries all seeds at once.
    renI, evalI_renI     renaming of variables; value = value at the composed point
    VarsLt W q           every variable of q is below W
    parP                 the side-by-side point: parP W p i = p (i / W) (i % W)
    parL                 the side-by-side layers
    reads_par            Reads of every seed ⇒ Reads of the side-by-side layers
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFoldGen

namespace LibAccSeedPar
open LibAccEvalI LibAccBMod LibAccFoldGen LibMod LibAccSubstI

def mapN (f : Nat → Nat) : List Nat → List Nat
  | [] => []
  | i :: is => f i :: mapN f is

def renI (f : Nat → Nat) : PolI → PolI
  | [] => []
  | (c, ms) :: r => (c, mapN f ms) :: renI f r

theorem monI_map (f : Nat → Nat) (p : Nat → Int) : ∀ ms, monI p (mapN f ms) = monI (fun i => p (f i)) ms
  | [] => rfl
  | i :: ms => by show p (f i) * monI p (mapN f ms) = p (f i) * monI (fun i => p (f i)) ms; rw [monI_map f p ms]

theorem evalI_renI (f : Nat → Nat) (p : Nat → Int) : ∀ q, evalI (renI f q) p = evalI q (fun i => p (f i))
  | [] => rfl
  | (c, ms) :: r => by
    show c * monI p (mapN f ms) + evalI (renI f r) p = c * monI (fun i => p (f i)) ms + evalI r (fun i => p (f i))
    rw [monI_map, evalI_renI f p r]

def AllLt (W : Nat) : List Nat → Prop
  | [] => True
  | i :: is => i < W ∧ AllLt W is

def VarsLt (W : Nat) : PolI → Prop
  | [] => True
  | (_, ms) :: r => AllLt W ms ∧ VarsLt W r

theorem monI_congr_lt (W : Nat) (p p' : Nat → Int) (h : ∀ i, i < W → p i = p' i) : ∀ ms, AllLt W ms → monI p ms = monI p' ms
  | [], _ => rfl
  | i :: ms, ⟨hi, hm⟩ => by show p i * monI p ms = p' i * monI p' ms; rw [h i hi, monI_congr_lt W p p' h ms hm]

theorem evalI_congr_lt (W : Nat) (p p' : Nat → Int) (h : ∀ i, i < W → p i = p' i) : ∀ q, VarsLt W q → evalI q p = evalI q p'
  | [], _ => rfl
  | (c, ms) :: r, ⟨hm, hr⟩ => by
    show c * monI p ms + evalI r p = c * monI p' ms + evalI r p'
    rw [monI_congr_lt W p p' h ms hm, evalI_congr_lt W p p' h r hr]

/-- the side-by-side point. -/
def parP (W : Nat) (p : Nat → Nat → Int) (i : Nat) : Int := p (dv W i) (md W i)

theorem parP_enc (W : Nat) (_hW : 0 < W) (p : Nat → Nat → Int) (σ v : Nat) (hv : v < W) : parP W p (σ * W + v) = p σ v := by
  have hu := md_unique (n := W) (a := σ * W + v) hv (show σ * W + v = W * σ + v by rw [Nat.mul_comm])
  unfold parP; rw [hu.1, hu.2]

def hdG (Ls : List LayG) : LayG := match Ls with
  | [] => (1, 0, fun _ => [], fun _ => 0)
  | L :: _ => L

def tlG (Ls : List LayG) : List LayG := match Ls with
  | [] => []
  | _ :: T => T

/-- the side-by-side layers, for a shape (moduli and depths, top first). -/
def parL (W : Nat) : List (Nat × Nat) → (Nat → List LayG) → List LayG
  | [], _ => []
  | (m, j) :: sh, f =>
    (m, j, (fun i => renI (fun v => dv W i * W + v) ((hdG (f (dv W i))).2.2.1 (md W i))),
      parP W (fun σ => (hdG (f σ)).2.2.2)) :: parL W sh (fun σ => tlG (f σ))

/-- seed σ's layers follow the shape and use variables below W. -/
def Shape (W : Nat) : List (Nat × Nat) → List LayG → Prop
  | [], Ls => Ls = []
  | (m, j) :: sh, Ls => ∃ Q p T, Ls = (m, j, Q, p) :: T ∧ (∀ g, VarsLt W (Q g)) ∧ Shape W sh T

/-- **Side-by-side layers read side-by-side values.** -/
theorem reads_par (W : Nat) (hW : 0 < W) : ∀ (sh : List (Nat × Nat)) (f : Nat → List LayG) (w : Nat → Nat → Int),
    (∀ σ, Shape W sh (f σ)) → (∀ σ, Reads (w σ) (f σ)) → Reads (parP W w) (parL W sh f)
  | [], _, _, _, _ => trivial
  | (m, j) :: sh, f, w, hS, hR => by
    show 0 < m ∧ (∀ i, bmod m (evalI (renI (fun v => dv W i * W + v) ((hdG (f (dv W i))).2.2.1 (md W i)))
        (parP W (fun σ => (hdG (f σ)).2.2.2))) = parP W w i ∧ (parP W w i = 0 ∨ parP W w i = 1)) ∧
      Reads (parP W (fun σ => (hdG (f σ)).2.2.2)) (parL W sh (fun σ => tlG (f σ)))
    have key : ∀ σ, ∃ Q p T, f σ = (m, j, Q, p) :: T ∧ (∀ g, VarsLt W (Q g)) ∧ Shape W sh T := hS
    refine ⟨?_, ?_, ?_⟩
    · match key 0 with
      | ⟨Q, p, T, e, _, _⟩ =>
        have h0 := hR 0
        rw [e] at h0
        exact h0.1
    · intro i
      match key (dv W i) with
      | ⟨Q, p, T, e, hv, _⟩ =>
        have hr := hR (dv W i)
        rw [e] at hr
        have e2 : evalI (renI (fun v => dv W i * W + v) ((hdG (f (dv W i))).2.2.1 (md W i)))
            (parP W (fun σ => (hdG (f σ)).2.2.2)) = evalI (Q (md W i)) p := by
          rw [e, evalI_renI]
          exact evalI_congr_lt W _ _ (fun v hvW => by
            show parP W (fun σ => (hdG (f σ)).2.2.2) (dv W i * W + v) = p v
            rw [parP_enc W hW _ _ v hvW, e]; rfl) _ (hv (md W i))
        rw [e2]
        exact hr.2.1 (md W i)
    · have hS' : ∀ σ, Shape W sh (tlG (f σ)) := fun σ => match key σ with
        | ⟨Q, p, T, e, _, hT⟩ => by rw [e]; exact hT
      have hR' : ∀ σ, Reads (hdG (f σ)).2.2.2 (tlG (f σ)) := fun σ => match key σ with
        | ⟨Q, p, T, e, _, _⟩ => by
          have hr := hR σ
          rw [e] at hr; rw [e]; exact hr.2.2
      exact reads_par W hW sh (fun σ => tlG (f σ)) (fun σ => (hdG (f σ)).2.2.2) hS' hR'

end LibAccSeedPar

#print axioms LibAccSeedPar.monI_map
#print axioms LibAccSeedPar.evalI_renI
#print axioms LibAccSeedPar.monI_congr_lt
#print axioms LibAccSeedPar.evalI_congr_lt
#print axioms LibAccSeedPar.parP_enc
#print axioms LibAccSeedPar.reads_par
