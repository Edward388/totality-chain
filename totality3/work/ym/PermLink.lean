/-
  ym/PermLink — T45C, UV2 step (f), tool: every permutation of the links preserves the product Haar integral.
  ym/SwapBlk has the exchange of two links; here the permutation is arbitrary, so every symmetry of the lattice that acts on links
  (space translations, exchanges of axes) is covered once its map of link numbers is written down.
    prodB_perm   Π_{c<n} f(τ c) = Π_{c<n} f(c) for τ injective on [0,n) with values in [0,n)
    bp_ren       block c of the renamed monomial is block τ c of the monomial
    integN_ren   **∫ F∘ren = ∫ F** for ren(d B + r) = σ(d) B + r, σ a permutation of the links with inverse τ
    ev_renP      the value of the renamed polynomial
  Lean 4 core only, no axioms.
-/
import ym.SwapBlk

namespace PermLink

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP RevBlock RevPart SwapBlk

theorem lt_of (n c : Nat) (h : c < n + 1) (hne : c ≠ n) : c < n := by
  cases Nat.lt_or_ge c n with
  | inl g => exact g
  | inr g => exact absurd (Nat.le_antisymm (Nat.le_of_lt_succ h) g) hne

/-- **a product over [0,n) does not change under a permutation** -/
theorem prodB_perm : ∀ (n : Nat) (τ : Nat → Nat) (f : Nat → Q), (∀ c, c < n → τ c < n) →
    (∀ c d, c < n → d < n → τ c = τ d → c = d) → prodB (fun c => f (τ c)) 0 n = prodB f 0 n
  | 0, _, _, _, _ => rfl
  | n + 1, τ, f, hm, hi => by
    have hn := Nat.lt_succ_self n
    have up : ∀ c, c < n → c < n + 1 := fun c h => Nat.lt_succ_of_lt h
    have ne : ∀ c, c < n → τ c ≠ τ n := fun c h e => Nat.lt_irrefl n (by
      have q := hi c n (up c h) hn e
      rw [q] at h
      exact h)
    cases Nat.lt_or_ge (τ n) n with
    | inr g =>
      have e : τ n = n := Nat.le_antisymm (Nat.le_of_lt_succ (hm n hn)) g
      rw [prodB_snoc, prodB_snoc, Nat.zero_add]
      show mulQ (prodB (fun c => f (τ c)) 0 n) (f (τ n)) = _
      rw [prodB_perm n τ f (fun c h => lt_of n _ (hm c (up c h)) (fun q => ne c h (q.trans e.symm)))
        (fun c d hc hd => hi c d (up c hc) (up d hd)), e]
    | inl g =>
      have hne : τ n ≠ n := ne_of_lt'' g
      have tt := tau_tau (τ n) n hne
      have m' : ∀ c, c < n → tau (τ n) n (τ c) < n := fun c h => by
        cases Nat.lt_or_ge (τ c) n with
        | inl k =>
          rw [tau_id (τ n) n (τ c) (fun q => ne c h q.symm) (ne_of_lt'' k).symm]
          exact k
        | inr k =>
          rw [Nat.le_antisymm (Nat.le_of_lt_succ (hm c (up c h))) k, tau_b _ _ hne]
          exact g
      have ih := prodB_perm n (fun c => tau (τ n) n (τ c)) (fun c => f (tau (τ n) n c)) m' (fun c d hc hd q => by
        have q2 := congrArg (tau (τ n) n) q
        have q3 : tau (τ n) n (tau (τ n) n (τ c)) = tau (τ n) n (tau (τ n) n (τ d)) := q2
        rw [tt, tt] at q3
        exact hi c d (up c hc) (up d hd) q3)
      have e1 : prodB (fun c => f (τ c)) 0 n = prodB (fun c => f (tau (τ n) n (tau (τ n) n (τ c)))) 0 n :=
        prodB_congr_lt _ _ n (fun c _ => by
          show f (τ c) = f (tau (τ n) n (tau (τ n) n (τ c)))
          rw [tt])
      have e2 := prodB_swap f (τ n) n (n + 1) g hn
      rw [prodB_snoc, Nat.zero_add] at e2
      rw [prodB_snoc, Nat.zero_add]
      show mulQ (prodB (fun c => f (τ c)) 0 n) (f (τ n)) = _
      rw [e1]
      refine Eq.trans ?_ e2
      show mulQ _ (f (τ n)) = mulQ _ (f (tau (τ n) n n))
      rw [tau_b _ _ hne]
      exact congrArg (fun t => mulQ t (f (τ n))) ih

/-- σ is a permutation of the links below n with inverse τ -/
structure Perm (n : Nat) (σ τ : Nat → Nat) : Prop where
  lt : ∀ c, c < n → τ c < n
  st : ∀ c, c < n → σ (τ c) = c
  ts : ∀ d, σ d < n → τ (σ d) = d

theorem beq_perm (n : Nat) (σ τ : Nat → Nat) (P : Perm n σ τ) (c d : Nat) (hc : c < n) : Nat.beq c (σ d) = Nat.beq (τ c) d := by
  cases e1 : Nat.beq c (σ d) with
  | true =>
    have e : c = σ d := SMatLook.beq_t e1
    have q : τ c = d := by
      rw [e]
      exact P.ts d (by rw [← e]; exact hc)
    rw [q, beq_rfl]
  | false =>
    cases e2 : Nat.beq (τ c) d with
    | false => rfl
    | true =>
      have e : τ c = d := SMatLook.beq_t e2
      rw [← e, P.st c hc, beq_rfl] at e1
      exact Bool.noConfusion e1

/-- the renaming of the variables: block d goes to block σ d -/
def IsRen (B : Nat) (σ R : Nat → Nat) : Prop := ∀ d r, r < B → R (d * B + r) = σ d * B + r

/-- **block c of the renamed monomial is block τ c of the monomial** -/
theorem bp_ren (B n : Nat) (hB : 0 < B) (σ τ R : Nat → Nat) (P : Perm n σ τ) (hR : IsRen B σ R) (c : Nat) (hc : c < n) (m : List Nat) :
    blockPart B c (m.map R) = blockPart B (τ c) m :=
  fm_congr (inB B c) (inB B (τ c)) (fun v => v - c * B) (fun v => v - τ c * B) R
    (fun v => by
      obtain ⟨d, r, hr, ev⟩ := VarDec.dm_ex B hB v
      subst ev
      rw [hR d r hr, inB_dec _ _ _ _ hr, inB_dec _ _ _ _ hr, beq_perm n σ τ P c d hc])
    (fun v h => by
      obtain ⟨d, r, hr, ev⟩ := VarDec.dm_ex B hB v
      subst ev
      rw [inB_dec _ _ _ _ hr] at h
      have e : τ c = d := SMatLook.beq_t h
      show R (d * B + r) - c * B = d * B + r - τ c * B
      rw [hR d r hr, ← e, P.st c hc, LibNatSub.add_sub_l, LibNatSub.add_sub_l]) m

/-- the renamed polynomial -/
def renP (R : Nat → Nat) (F : MP) : MP := F.map (fun t => (t.1, t.2.map R))

theorem ev_renP (ρ : Nat → Q) (R : Nat → Nat) : ∀ F : MP, evP ρ (renP R F) = evP (fun v => ρ (R v)) F
  | [] => rfl
  | (c, m) :: r => by
    show addQ (mulQ c (evMono ρ (m.map R))) (evP ρ (renP R r)) = addQ (mulQ c (evMono (fun v => ρ (R v)) m)) _
    rw [HaarSwap.evMono_map, ev_renP ρ R r]

section
variable (G : GG) (h : MP → Q)

theorem integMono_ren (n : Nat) (hB : 0 < 2 * G.N * G.N) (σ τ R : Nat → Nat) (P : Perm n σ τ) (hR : IsRen (2 * G.N * G.N) σ R) (m : List Nat) :
    integMonoN G h n (m.map R) = integMonoN G h n m := by
  unfold integMonoN
  rw [foldr_prodB, foldr_prodB, ← prodB_perm n τ (fun c => h [(oneQ, blockPart (2 * G.N * G.N) c m)]) P.lt (fun c d hc hd e => by
    have q := congrArg σ e
    rw [P.st c hc, P.st d hd] at q
    exact q)]
  exact prodB_congr_lt _ _ n (fun c hc => congrArg (fun l => h [(oneQ, l)]) (bp_ren _ n hB σ τ R P hR c hc m))

/-- **every permutation of the links preserves the product Haar integral** -/
theorem integN_ren (n : Nat) (hB : 0 < 2 * G.N * G.N) (σ τ R : Nat → Nat) (P : Perm n σ τ) (hR : IsRen (2 * G.N * G.N) σ R) :
    ∀ F : MP, integN G h n (renP R F) = integN G h n F
  | [] => rfl
  | (c, m) :: r => by
    show addQ (mulQ c (integMonoN G h n (m.map R))) (integN G h n (renP R r)) = addQ (mulQ c (integMonoN G h n m)) (integN G h n r)
    rw [integMono_ren G h n hB σ τ R P hR, integN_ren n hB σ τ R P hR r]

end

end PermLink

#print axioms PermLink.prodB_perm
#print axioms PermLink.bp_ren
#print axioms PermLink.ev_renP
#print axioms PermLink.integN_ren
