/-
  lib/AJMult.lean — T46 shared library (G2520, for agent1 (CM forms of weight j + 1)):
  sums of an arbitrary function over duplicate-free lists, and the β^j coefficients at p^m n:
    sumF, removeF, sumF_eq       Σ f over duplicate-free lists depends only on the members
    sumF_app, sumF_mapM, sumF_prodList   (f multiplicative)
    pw_mul_distrib               (ab)^j = a^j b^j
    sumPow_eq                    LibAHeckeJ.sumPow = sumF (· ^ j)
    aJ_pmn                       p split, p ∤ n:  aJ(p^m n) = aJ(p^m) aJ(n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AHeckeJ
import lib.APow
import lib.AQPow

namespace LibAJMult
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibNrmDec LibNormList
  LibNormSplit LibASum LibHeckeS LibInertA LibFactorStrict LibApq LibAPn LibARec LibAPow LibAHeckeJ LibAQPow

def sumF (f : Int × Int → Int × Int) : List (Int × Int) → Int × Int
  | [] => (0, 0)
  | g :: L => add (f g) (sumF f L)

theorem add_left_comm' : ∀ a b c : Int × Int, add a (add b c) = add b (add a c)
  | (a1, a2), (b1, b2), (c1, c2) => by
    show ((a1 + (b1 + c1), a2 + (b2 + c2)) : Int × Int) = (b1 + (a1 + c1), b2 + (a2 + c2))
    exact pair_eq (by lib_int) (by lib_int)

theorem removeF (f : Int × Int → Int × Int) (a : Int × Int) : ∀ M : List (Int × Int), ND M → a ∈ M →
    ∃ M' : List (Int × Int), ND M' ∧ sumF f M = add (f a) (sumF f M') ∧ (∀ g, g ∈ M' ↔ (g ∈ M ∧ g ≠ a))
  | [], _, h => nomatch h
  | b :: M0, ND.cons hb hM0, h => by
    cases mem_cons_split h with
    | inl e =>
      refine ⟨M0, hM0, by rw [e]; rfl, fun g => ⟨fun hg => ⟨List.Mem.tail b hg, fun eg => ?_⟩, fun ⟨hg, ne⟩ => ?_⟩⟩
      · rw [eg, e] at hg; exact hb hg
      · cases mem_cons_split hg with
        | inl eb => exact absurd (eb.trans e.symm) ne
        | inr h' => exact h'
    | inr h' =>
      obtain ⟨M0', hND, hsum, hmem⟩ := removeF f a M0 hM0 h'
      refine ⟨b :: M0', ND.cons (fun hb' => hb ((hmem b).1 hb').1) hND, ?_, fun g => ⟨fun hg => ?_, fun ⟨hg, ne⟩ => ?_⟩⟩
      · show add (f b) (sumF f M0) = add (f a) (add (f b) (sumF f M0'))
        rw [hsum, add_left_comm']
      · cases mem_cons_split hg with
        | inl eg => exact ⟨by rw [eg]; exact List.Mem.head M0, fun ega => hb (by rw [← eg, ega]; exact h')⟩
        | inr hg' => exact ⟨List.Mem.tail b ((hmem g).1 hg').1, ((hmem g).1 hg').2⟩
      · cases mem_cons_split hg with
        | inl eg => rw [eg]; exact List.Mem.head M0'
        | inr hg' => exact List.Mem.tail b ((hmem g).2 ⟨hg', ne⟩)

/-- **Σ f over duplicate-free lists depends only on the members.** -/
theorem sumF_eq (f : Int × Int → Int × Int) : ∀ L : List (Int × Int), ND L → ∀ M : List (Int × Int), ND M →
    (∀ g, g ∈ L ↔ g ∈ M) → sumF f L = sumF f M
  | [], _, M, _, h => by
    rw [nil_of_empty M (fun g hg => nomatch ((h g).2 hg))]
  | a :: L, ND.cons ha hL, M, hM, h => by
    obtain ⟨M', hM', hs, hmem⟩ := removeF f a M hM ((h a).1 (List.Mem.head L))
    rw [hs]
    show add (f a) (sumF f L) = add (f a) (sumF f M')
    rw [sumF_eq f L hL M' hM' (fun g => ⟨fun hg => (hmem g).2 ⟨(h g).1 (List.Mem.tail a hg), fun eg => ha (eg ▸ hg)⟩,
      fun hg => by
        obtain ⟨hgM, ne⟩ := (hmem g).1 hg
        cases mem_cons_split ((h g).2 hgM) with
        | inl e => exact absurd e ne
        | inr h' => exact h'⟩)]

theorem add_assoc' : ∀ a b c : Int × Int, add (add a b) c = add a (add b c)
  | (a1, a2), (b1, b2), (c1, c2) => by
    show ((a1 + b1 + c1, a2 + b2 + c2) : Int × Int) = (a1 + (b1 + c1), a2 + (b2 + c2))
    exact pair_eq (by lib_int) (by lib_int)

theorem sumF_app (f : Int × Int → Int × Int) : ∀ A B : List (Int × Int), sumF f (A ++ B) = add (sumF f A) (sumF f B)
  | [], B => by
    show sumF f B = add (0, 0) (sumF f B)
    obtain ⟨s1, s2⟩ := sumF f B
    show ((s1, s2) : Int × Int) = (0 + s1, 0 + s2)
    exact pair_eq (by lib_int) (by lib_int)
  | a :: A, B => by
    show add (f a) (sumF f (A ++ B)) = add (add (f a) (sumF f A)) (sumF f B)
    rw [sumF_app f A B, add_assoc']

theorem sumF_mapM (K : Int) (f : Int × Int → Int × Int) (hf : ∀ a b, f (mul K a b) = mul K (f a) (f b))
    (a : Int × Int) : ∀ B : List (Int × Int), sumF f (mapM K a B) = mul K (f a) (sumF f B)
  | [] => by
    show ((0, 0) : Int × Int) = mul K (f a) (0, 0)
    exact (mul_zero' K _).symm
  | b :: B => by
    show add (f (mul K a b)) (sumF f (mapM K a B)) = mul K (f a) (add (f b) (sumF f B))
    rw [hf, sumF_mapM K f hf a B, mul_add']

theorem sumF_prodList (K : Int) (f : Int × Int → Int × Int) (hf : ∀ a b, f (mul K a b) = mul K (f a) (f b)) :
    ∀ A B : List (Int × Int), sumF f (prodList K A B) = mul K (sumF f A) (sumF f B)
  | [], B => by
    show ((0, 0) : Int × Int) = mul K (0, 0) (sumF f B)
    rw [mul_comm]; exact (mul_zero' K _).symm
  | a :: A, B => by
    show sumF f (mapM K a B ++ prodList K A B) = mul K (add (f a) (sumF f A)) (sumF f B)
    rw [sumF_app, sumF_mapM K f hf, sumF_prodList K f hf A B, add_mul']

theorem pw_mul_distrib (K : Int) (a b : Int × Int) : ∀ j, pw K (mul K a b) j = mul K (pw K a j) (pw K b j)
  | 0 => by
    show ((1, 0) : Int × Int) = mul K (1, 0) (1, 0)
    rw [one_mul']
  | j + 1 => by
    show mul K (mul K a b) (pw K (mul K a b) j) = mul K (mul K a (pw K a j)) (mul K b (pw K b j))
    rw [pw_mul_distrib K a b j]
    rw [← mul_assoc, ← mul_assoc, mul_assoc K b (pw K a j), mul_comm K b (pw K a j), ← mul_assoc K (pw K a j) b]

theorem sumPow_eq (K : Int) (j : Nat) : ∀ L, sumPow K j L = sumF (fun g => pw K g j) L
  | [] => rfl
  | g :: L => by
    show add (pw K g j) (sumPow K j L) = add (pw K g j) (sumF _ L)
    rw [sumPow_eq K j L]

/-- **aJ(p^m n) = aJ(p^m) aJ(n) at a split prime, p ∤ n.** -/
theorem aJ_pmn (k e j : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y))
    (n : Nat) (hpn : ¬ p ∣ n) (m : Nat) :
    aJ k e j (pN p m * n) = mul ((k + 2 : Nat) : Int) (aJ k e j (pN p m)) (aJ k e j n) := by
  have hD := prime_of_table h1 hp
  have hd : ¬ IDv (p : Int) (4 * ((k + 2 : Nat) : Int) - 1) := by rw [hK]; exact p_ndvd_d hD hp1 hpd
  have hf : ∀ a b, (fun g => pw ((k + 2 : Nat) : Int) g j) (mul ((k + 2 : Nat) : Int) a b) =
      mul ((k + 2 : Nat) : Int) ((fun g => pw ((k + 2 : Nat) : Int) g j) a) ((fun g => pw ((k + 2 : Nat) : Int) g j) b) :=
    fun a b => pw_mul_distrib _ a b j
  have char := pmn_char k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ n m
  have nd := pmn_nd k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ n hpn m
  have hpow : aJ k e j (pN p m) = sumF (fun g => pw ((k + 2 : Nat) : Int) g j) (G ((k + 2 : Nat) : Int) (x, y) m) := by
    show sumPow _ j _ = _
    rw [sumPow_eq]
    exact sumF_eq _ _ (nd_nrmL k e _) _ (nd_G k hP hp1 x y hxy hd m) (G_char k e h1 hp hn hpm hK hP hp1 x y hxy hπ m)
  show sumPow _ j (nrmL k e (pN p m * n)) = _
  rw [sumPow_eq, sumF_eq _ _ (nd_nrmL k e _) _ nd char, sumF_prodList _ _ hf, hpow]
  show _ = mul _ _ (sumPow _ j (nrmL k e n))
  rw [sumPow_eq]

end LibAJMult

#print axioms LibAJMult.sumF_eq
#print axioms LibAJMult.sumF_prodList
#print axioms LibAJMult.pw_mul_distrib
#print axioms LibAJMult.sumPow_eq
#print axioms LibAJMult.aJ_pmn

#print axioms LibAJMult.add_left_comm'
#print axioms LibAJMult.removeF
#print axioms LibAJMult.add_assoc'
#print axioms LibAJMult.sumF_app
#print axioms LibAJMult.sumF_mapM
