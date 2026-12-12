/-
  lang/FixFp — the Frobenius-fixed elements of a field over ℤ/ℓ are the elements of ℤ/ℓ
  (LGL P2d-0, T4, Tr23c-1: unramified levels are Galois). For a prime ℓ = j + 2, a field L with a zero test,
  1 ≠ 0 and no zero divisors, and a ring map φ : ℤ/ℓ → L,
      x^ℓ = x  ⇒  x = φ(c) for some c ∈ ℤ/ℓ.                                                      (fix_fp)
  The ℓ images φ(c) are distinct roots of X^ℓ − X; a further root would give ℓ + 1 distinct roots of a nonzero
  polynomial with ℓ + 1 coefficients (LibPoly.roots_lt). Membership in the image is decided by the zero test.
    natL_lt, mem_map_ex, len_map, dist_allZp, phi_ne, dist_map, pw_map, ev_qL, root_qL, not_allZ, len_qL,
    find_or, fix_fp
  Lean 4 core plus lang/UnramLayer; proofs by hand (lib_ring), no axioms.
-/
import lang.UnramLayer

namespace FixFp

open DetChain
open LibPoly (ev AllZ Dist)
open Found.Mot55 (RHom)
open ResEuclid (FieldT)

/-- the elements of natL M are < M. -/
theorem natL_lt : ∀ (M b : Nat), b ∈ RatGood.natL M → b < M
  | 0, _, h => (IrrProd.nil_false _ h).elim
  | M + 1, b, h => by
    cases h with
    | head => exact Nat.lt_succ_self M
    | tail _ h' => exact Nat.lt_succ_of_lt (natL_lt M b h')

/-- membership in a mapped list. -/
theorem mem_map_ex {α β : Type} (f : α → β) (b : β) : ∀ l : List α, b ∈ l.map f → Exists fun a => a ∈ l ∧ b = f a
  | [], h => (IrrProd.nil_false _ h).elim
  | a :: l, h => by
    cases h with
    | head => exact Exists.intro a (And.intro (List.Mem.head l) rfl)
    | tail _ h' =>
      match mem_map_ex f b l h' with
      | ⟨c, hc, he⟩ => exact Exists.intro c (And.intro (List.Mem.tail a hc) he)

theorem len_map {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map f l)

/-- the residues 0, …, m are distinct in ℤ/(m + 1). -/
theorem dist_natL (m : Nat) : ∀ M, M ≤ m + 1 → Dist ((RatGood.natL M).map (ZMod.mk m))
  | 0, _ => trivial
  | M + 1, hM => And.intro (fun b hb he => by
      obtain ⟨a, ha, hb'⟩ := mem_map_ex (ZMod.mk m) b _ hb
      have hlt := natL_lt M a ha
      have hv : ZMod.md m a = ZMod.md m M := congrArg Subtype.val (hb'.symm.trans he)
      rw [ZMod.md_small m a (Nat.lt_of_lt_of_le hlt (Nat.le_of_succ_le hM)),
        ZMod.md_small m M (Nat.lt_of_succ_le hM)] at hv
      rw [hv] at hlt
      exact Nat.lt_irrefl M hlt)
    (dist_natL m M (Nat.le_of_succ_le hM))

theorem dist_allZp (m : Nat) : Dist (FinFac.allZp m) := dist_natL m (m + 1) (Nat.le_refl _)

section field
variable {T : Type} (L : CRing T) (j : Nat) (φ : RHom (ZMod.ring (j + 1)) L)

/-- a ring map out of ℤ/ℓ into a ring with 1 ≠ 0 is injective. -/
theorem phi_ne (h10 : L.one = L.zero → False)
    (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (a b : ZMod.Zp (j + 1)) (hab : a ≠ b) : φ.f a ≠ φ.f b := fun he => by
  have hd : φ.f ((ZMod.ring (j + 1)).add a ((ZMod.ring (j + 1)).neg b)) = L.zero := by
    rw [φ.add, φ.neg, he]
    lib_ring
  cases Nat.decEq ((ZMod.ring (j + 1)).add a ((ZMod.ring (j + 1)).neg b)).val 0 with
  | isTrue h0 =>
    have hz : (ZMod.ring (j + 1)).add a ((ZMod.ring (j + 1)).neg b) = (ZMod.ring (j + 1)).zero := Subtype.ext h0
    apply hab
    have e : a = (ZMod.ring (j + 1)).add ((ZMod.ring (j + 1)).add a ((ZMod.ring (j + 1)).neg b)) b := by lib_ring
    rw [e, hz]
    lib_ring
  | isFalse h0 =>
    have hnz : (ZMod.ring (j + 1)).add a ((ZMod.ring (j + 1)).neg b) ≠ (ZMod.ring (j + 1)).zero :=
      fun hz => h0 (congrArg Subtype.val hz)
    have hi := congrArg φ.f (ZMod.inv_exists j hpr _ hnz)
    rw [φ.mul, hd, φ.one] at hi
    apply h10
    rw [← hi]
    lib_ring

/-- an injective map keeps a list distinct. -/
theorem dist_map {α : Type} (f : α → T) (hf : ∀ a b, a ≠ b → f a ≠ f b) : ∀ l : List α, Dist l → Dist (l.map f)
  | [], _ => trivial
  | a :: l, hd => And.intro (fun b hb => by
      obtain ⟨c, hc, he⟩ := mem_map_ex f b l hb
      rw [he]
      exact hf c a (hd.1 c hc))
    (dist_map f hf l hd.2)

theorem pw_map (a : ZMod.Zp (j + 1)) : ∀ n, φ.f (Frobenius.pw (ZMod.ring (j + 1)) a n) = Frobenius.pw L (φ.f a) n
  | 0 => φ.one
  | n + 1 => by
    show φ.f ((ZMod.ring (j + 1)).mul (Frobenius.pw (ZMod.ring (j + 1)) a n) a) = L.mul (Frobenius.pw L (φ.f a) n) (φ.f a)
    rw [φ.mul, pw_map a n]

/-- X^ℓ − X as a coefficient list. -/
def qL : List T := L.zero :: L.neg L.one :: (List.replicate j L.zero ++ [L.one])

theorem ev_rep (x : T) : ∀ k, ev L (List.replicate k L.zero ++ [L.one]) x = Frobenius.pw L x k
  | 0 => by
    show L.add L.one (L.mul x L.zero) = L.one
    lib_ring
  | k + 1 => by
    show L.add L.zero (L.mul x (ev L (List.replicate k L.zero ++ [L.one]) x)) = L.mul (Frobenius.pw L x k) x
    rw [ev_rep x k]
    lib_ring

theorem ev_qL (x : T) : ev L (qL L j) x = L.add (Frobenius.pw L x (j + 1 + 1)) (L.neg x) := by
  show L.add L.zero (L.mul x (L.add (L.neg L.one) (L.mul x (ev L (List.replicate j L.zero ++ [L.one]) x)))) = _
  rw [ev_rep]
  show _ = L.add (L.mul (L.mul (Frobenius.pw L x j) x) x) (L.neg x)
  lib_ring

theorem root_qL (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (c : ZMod.Zp (j + 1)) : ev L (qL L j) (φ.f c) = L.zero := by
  rw [ev_qL, ← pw_map L j φ, ZMod.fermat j hpr]
  lib_ring

theorem not_allZ_rep (h10 : L.one = L.zero → False) : ∀ k, AllZ L (List.replicate k L.zero ++ [L.one]) → False
  | 0, h => h10 h.1
  | k + 1, h => not_allZ_rep h10 k h.2

theorem len_rep : ∀ k, (List.replicate k L.zero ++ [L.one]).length = k + 1
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (len_rep k)

/-- decide whether x lies in the image of a list of residues. -/
theorem find_or (FL : FieldT L) (h10 : L.one = L.zero → False) (x : T) : ∀ l : List (ZMod.Zp (j + 1)),
    (Exists fun c => x = φ.f c) ∨ (∀ c, c ∈ l → x ≠ φ.f c)
  | [] => Or.inr (fun c h => (IrrProd.nil_false c h).elim)
  | c :: l => by
    cases hz : FL.Z.isZ (L.add x (L.neg (φ.f c))) with
    | true =>
      have h0 := FL.Z.sound _ hz
      refine Or.inl (Exists.intro c ?_)
      have e : x = L.add (L.add x (L.neg (φ.f c))) (φ.f c) := by lib_ring
      rw [e, h0]
      lib_ring
    | false =>
      have hi := FL.inv_mul _ hz
      have hne : x ≠ φ.f c := fun he => by
        rw [he] at hi
        apply h10
        rw [← hi]
        have e : L.add (φ.f c) (L.neg (φ.f c)) = L.zero := by lib_ring
        rw [e]
        lib_ring
      cases find_or FL h10 x l with
      | inl h => exact Or.inl h
      | inr h => exact Or.inr (fun d hd => by
          cases hd with
          | head => exact hne
          | tail _ hd' => exact h d hd')

/-- **x^ℓ = x ⇒ x ∈ ℤ/ℓ.** -/
theorem fix_fp (FL : FieldT L) (h10 : L.one = L.zero → False) (hL : NoZD L)
    (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (x : T) (hx : Frobenius.pw L x (j + 1 + 1) = x) : Exists fun c => x = φ.f c := by
  cases find_or L j φ FL h10 x (FinFac.allZp (j + 1)) with
  | inl h => exact h
  | inr hn =>
    exfalso
    have hd : Dist (x :: (FinFac.allZp (j + 1)).map φ.f) :=
      And.intro (fun b hb he => by
          obtain ⟨c, hc, hbe⟩ := mem_map_ex φ.f b _ hb
          exact hn c hc (he.symm.trans hbe))
        (dist_map φ.f (phi_ne L j φ h10 hpr) _ (dist_allZp (j + 1)))
    have hr : ∀ y, y ∈ x :: (FinFac.allZp (j + 1)).map φ.f → ev L (qL L j) y = L.zero := fun y hy => by
      cases hy with
      | head =>
        rw [ev_qL, hx]
        lib_ring
      | tail _ hy' =>
        obtain ⟨c, _, he⟩ := mem_map_ex φ.f y _ hy'
        rw [he]
        exact root_qL L j φ hpr c
    have hlt := LibPoly.roots_lt L hL (qL L j) _ (fun h => not_allZ_rep L h10 j h.2.2) hd hr
    have h1 : (x :: (FinFac.allZp (j + 1)).map φ.f).length = j + 1 + 1 + 1 := by
      show (List.map φ.f (List.map (ZMod.mk (j + 1)) (RatGood.natL (j + 1 + 1)))).length + 1 = _
      rw [len_map, len_map, RatGood.natL_len]
    have h2 : (qL L j).length = j + 1 + 1 + 1 := congrArg (fun n => n + 1 + 1) (len_rep L j)
    rw [h1, h2] at hlt
    exact Nat.lt_irrefl _ hlt

end field

end FixFp

#print axioms FixFp.natL_lt
#print axioms FixFp.mem_map_ex
#print axioms FixFp.len_map
#print axioms FixFp.dist_natL
#print axioms FixFp.dist_allZp
#print axioms FixFp.phi_ne
#print axioms FixFp.dist_map
#print axioms FixFp.pw_map
#print axioms FixFp.qL
#print axioms FixFp.ev_rep
#print axioms FixFp.ev_qL
#print axioms FixFp.root_qL
#print axioms FixFp.not_allZ_rep
#print axioms FixFp.len_rep
#print axioms FixFp.find_or
#print axioms FixFp.fix_fp
