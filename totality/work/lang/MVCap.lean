/-
  lang/MVCap — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris), the cap product respects the Mayer–Vietoris
  decomposition. For complexes A, B closed under faces (lang/MVGlue.Closed) and chains supported in them:
      a face-closed complex contains every front face σ.take n and back face σ.drop p of its simplices
                                                                                       (take_in, drop_in)
      the cap product and the boundary of a chain supported in A are supported in A    (cap_supp, bd_supp)
      γ ∩ φ only sees φ on A when γ is supported in A                                  (cap_restr)
      for a fundamental chain split as γ_A + γ_B and a cochain glued from φ on A and ψ on B (agreeing on A ∩ B),
        (γ_A + γ_B) ∩ glue(φ, ψ) = γ_A ∩ φ + γ_B ∩ ψ                                    (cap_glue, ev_cap_glue)
  This is the commutativity of the restriction squares between the cap product on A ∪ B and those on A and B, the
  first step in comparing the Mayer–Vietoris sequences of cohomology and homology under [X] ∩ −.
    nil_in, closed_cons, take_in, drop_in, SuppIn, supp_app, faces_supp, bd_supp, cap_supp, capc_app, cap_restr,
    cap_glue, ev_cap_glue
  Lean 4 core plus lang/MVGlue, lib/SimpCap; proofs by hand, no axioms.
-/
import lang.MVGlue
import lib.SimpCap

namespace MVCap

open DetChain LibSum SimpCup SimpCob MVGlue LibSimpCap

/-- a face-closed complex containing a simplex contains the empty face. -/
theorem nil_in (A : List Nat → Bool) (hA : Closed A) : ∀ l : List Nat, A l = true → A [] = true
  | [], h => h
  | x :: l, h => nil_in A hA l (hA (x :: l) 0 h)

/-- the link-style shift of a face-closed complex is face-closed. -/
theorem closed_cons (A : List Nat → Bool) (hA : Closed A) (x : Nat) : Closed (fun m => A (x :: m)) :=
  fun σ i h => hA (x :: σ) (i + 1) h

/-- **front faces** stay in a face-closed complex. -/
theorem take_in : ∀ (l : List Nat) (A : List Nat → Bool), Closed A → ∀ n : Nat, A l = true → A (l.take n) = true
  | [], A, _, n, h => by rw [take_nil']; exact h
  | _ :: _, A, hA, 0, h => nil_in A hA _ h
  | x :: l, A, hA, n + 1, h => take_in l (fun m => A (x :: m)) (closed_cons A hA x) n h

/-- **back faces** stay in a face-closed complex. -/
theorem drop_in (A : List Nat → Bool) (hA : Closed A) : ∀ (l : List Nat) (p : Nat), A l = true → A (l.drop p) = true
  | _, 0, h => h
  | [], _ + 1, h => h
  | x :: l, p + 1, h => drop_in A hA l p (hA (x :: l) 0 h)

section
variable {R : Type} (K : CRing R)

/-- every simplex of the chain lies in A. -/
def SuppIn (A : List Nat → Bool) : Chn R → Prop
  | [] => True
  | e :: γ => A e.1 = true ∧ SuppIn A γ

theorem supp_app (A : List Nat → Bool) : ∀ (γ γ' : Chn R), SuppIn A γ → SuppIn A γ' → SuppIn A (γ ++ γ')
  | [], _, _, h' => h'
  | _ :: γ, γ', h, h' => ⟨h.1, supp_app A γ γ' h.2 h'⟩

theorem faces_supp (A : List Nat → Bool) (hA : Closed A) (s : List Nat) (hs : A s = true) (c : R) :
    ∀ is : List Nat, SuppIn A (is.map (fun i => (del s i, K.mul (sg K i) c)))
  | [] => trivial
  | i :: is => ⟨hA s i hs, faces_supp A hA s hs c is⟩

/-- **the boundary of a chain in A lies in A.** -/
theorem bd_supp (A : List Nat → Bool) (hA : Closed A) (n : Nat) : ∀ γ : Chn R, SuppIn A γ → SuppIn A (bdc K n γ)
  | [], _ => trivial
  | e :: γ, h => show SuppIn A (faces K n e.1 e.2 ++ bdc K n γ) from
    supp_app A _ _ (faces_supp K A hA e.1 h.1 e.2 (rng (n + 1))) (bd_supp A hA n γ h.2)

/-- **the cap product of a chain in A lies in A.** -/
theorem cap_supp (A : List Nat → Bool) (hA : Closed A) (p : Nat) (φ : List Nat → R) :
    ∀ γ : Chn R, SuppIn A γ → SuppIn A (capc K p φ γ)
  | [], _ => trivial
  | e :: γ, h => ⟨drop_in A hA e.1 p h.1, cap_supp A hA p φ γ h.2⟩

theorem capc_app (p : Nat) (φ : List Nat → R) : ∀ γ γ' : Chn R, capc K p φ (γ ++ γ') = capc K p φ γ ++ capc K p φ γ'
  | [], _ => rfl
  | e :: γ, γ' => by
    show (e.1.drop p, K.mul e.2 (φ (e.1.take (p + 1)))) :: capc K p φ (γ ++ γ')
      = (e.1.drop p, K.mul e.2 (φ (e.1.take (p + 1)))) :: (capc K p φ γ ++ capc K p φ γ')
    rw [capc_app p φ γ γ']

/-- **γ ∩ φ only sees φ on A** when γ is supported in A. -/
theorem cap_restr (A : List Nat → Bool) (hA : Closed A) (p : Nat) (φ φ' : List Nat → R)
    (hφ : ∀ σ, A σ = true → φ σ = φ' σ) : ∀ γ : Chn R, SuppIn A γ → capc K p φ γ = capc K p φ' γ
  | [], _ => rfl
  | e :: γ, h => by
    show (e.1.drop p, K.mul e.2 (φ (e.1.take (p + 1)))) :: capc K p φ γ
      = (e.1.drop p, K.mul e.2 (φ' (e.1.take (p + 1)))) :: capc K p φ' γ
    rw [hφ _ (take_in e.1 A hA (p + 1) h.1), cap_restr A hA p φ φ' hφ γ h.2]

/-- **the cap product respects the Mayer–Vietoris decomposition.** -/
theorem cap_glue (A B : List Nat → Bool) (hA : Closed A) (hB : Closed B) (p : Nat) (φ ψ : List Nat → R)
    (hag : ∀ σ, A σ = true → B σ = true → φ σ = ψ σ) (γA γB : Chn R) (hγA : SuppIn A γA) (hγB : SuppIn B γB) :
    capc K p (glue A φ ψ) (γA ++ γB) = capc K p φ γA ++ capc K p ψ γB := by
  rw [capc_app, cap_restr K A hA p (glue A φ ψ) φ (fun σ h => glue_left A φ ψ σ h) γA hγA,
    cap_restr K B hB p (glue A φ ψ) ψ (fun σ h => glue_right A B φ ψ hag σ h) γB hγB]

/-- paired form: ⟨χ, (γ_A + γ_B) ∩ glue(φ, ψ)⟩ = ⟨χ, γ_A ∩ φ⟩ + ⟨χ, γ_B ∩ ψ⟩. -/
theorem ev_cap_glue (A B : List Nat → Bool) (hA : Closed A) (hB : Closed B) (p : Nat) (φ ψ χ : List Nat → R)
    (hag : ∀ σ, A σ = true → B σ = true → φ σ = ψ σ) (γA γB : Chn R) (hγA : SuppIn A γA) (hγB : SuppIn B γB) :
    ev K χ (capc K p (glue A φ ψ) (γA ++ γB)) = K.add (ev K χ (capc K p φ γA)) (ev K χ (capc K p ψ γB)) := by
  rw [cap_glue K A B hA hB p φ ψ hag γA γB hγA hγB, ev_app]

end

end MVCap

#print axioms MVCap.nil_in
#print axioms MVCap.closed_cons
#print axioms MVCap.take_in
#print axioms MVCap.drop_in
#print axioms MVCap.supp_app
#print axioms MVCap.faces_supp
#print axioms MVCap.bd_supp
#print axioms MVCap.cap_supp
#print axioms MVCap.capc_app
#print axioms MVCap.cap_restr
#print axioms MVCap.cap_glue
#print axioms MVCap.ev_cap_glue
