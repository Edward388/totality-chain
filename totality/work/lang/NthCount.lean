/-
  lang/NthCount — T49, cycle 582: **exactly (p − 1)/n nonzero n-th powers mod p** (n | p − 1): with p − 1 = n·k,
    #{a ∈ 𝔽_p : a^k = 1} = k,
  i.e. (NthPow.nth_crit) the n-th powers form a subgroup of index n, the kernel of the n-th power residue symbol.

    rs, rs_add, rs_one       finite sums Σ_{s<L} h(s) and their splitting
    pows_rs                  Σ over DLog.pows is a range sum of g^s
    block                    a^k = 1 for a = g^(nt + r), r < n  ⇔  r = 0
    count_nth
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.NthPow
import lang.LucMul
import lang.ChebAll

namespace NthPow

open FTAChain ZMod OrdMul YMChain FiniteRecChain

def rs (h : Nat → Int) : Nat → Int
  | 0 => 0
  | L + 1 => h L + rs h L

theorem rs_add (h : Nat → Int) (a : Nat) : ∀ b, rs h (a + b) = rs (fun s => h (a + s)) b + rs h a
  | 0 => by show rs h a = 0 + rs h a; lib_int
  | b + 1 => by show h (a + b) + rs h (a + b) = (h (a + b) + rs (fun s => h (a + s)) b) + rs h a; rw [rs_add h a b]; lib_int

theorem rs_one : ∀ n, rs (fun r => if r = 0 then 1 else 0) (n + 1) = 1
  | 0 => rfl
  | n + 1 => by
    show (if n + 1 = 0 then (1 : Int) else 0) + rs (fun r => if r = 0 then 1 else 0) (n + 1) = 1
    rw [rs_one n, ite_neg' _ _ (fun e => Nat.noConfusion e)]; lib_int

variable (J : Nat) (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1)

def F1 (k : Nat) (a : Zp (J + 1)) : Int := if Frobenius.pw (ring (J + 1)) a k = (ring (J + 1)).one then 1 else 0

theorem pows_rs (f : Zp (J + 1) → Int) (g : Zp (J + 1)) : ∀ n, sumK LibInt.intR f (DLog.pows J g n) = rs (fun s => f (Frobenius.pw (ring (J + 1)) g s)) n
  | 0 => rfl
  | n + 1 => by
    show f (Frobenius.pw (ring (J + 1)) g n) + sumK LibInt.intR f (DLog.pows J g n) = _
    rw [pows_rs f g n]; rfl

theorem block (n k : Nat) (hnk : J + 1 = n * k) (g : Zp (J + 1)) (hg : Ord (ring (J + 1)) g (J + 1)) (t r : Nat) (hr : r < n) :
    F1 J k (Frobenius.pw (ring (J + 1)) g (n * t + r)) = if r = 0 then 1 else 0 := by
  obtain ⟨⟨n', hn'⟩, ⟨k', hk'⟩⟩ := pos_of_mul J n k hnk
  have e : Frobenius.pw (ring (J + 1)) (Frobenius.pw (ring (J + 1)) g (n * t + r)) k = Frobenius.pw (ring (J + 1)) g (r * k) := by
    have one_pw : ∀ t, Frobenius.pw (ring (J + 1)) (ring (J + 1)).one t = (ring (J + 1)).one := by
      intro t; induction t with
      | zero => rfl
      | succ t ih => show (ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) (ring (J + 1)).one t) (ring (J + 1)).one = _; rw [ih]; exact (ring (J + 1)).one_mul _
    rw [TwoPower.pwpow, show (n * t + r) * k = (n * k) * t + r * k by lib_nat, HasseCM.pw_add', ← TwoPower.pwpow, ← hnk, hg.1, one_pw]
    exact (ring (J + 1)).one_mul _
  unfold F1
  rw [e]
  cases r with
  | zero => rw [ite_pos' _ _ (show Frobenius.pw (ring (J + 1)) g (0 * k) = (ring (J + 1)).one by rw [Nat.zero_mul]; rfl), ite_pos' _ _ rfl]
  | succ r =>
    rw [ite_neg' _ _ (fun e => Nat.noConfusion e)]
    apply ite_neg'
    intro h1
    obtain ⟨c, hc⟩ := hg.2 _ h1
    obtain ⟨d, hd⟩ := Cheb.le_dest2 (r + 1 + 1) n hr
    rw [hnk] at hc
    cases c with
    | zero =>
      have h00 : (r + 1) * k = 0 := hc.trans (Nat.mul_zero _)
      rw [hk'] at h00
      exact Nat.noConfusion ((show (r + 1) * (k' + 1) = (r * (k' + 1) + k') + 1 by lib_nat).symm.trans h00)
    | succ c =>
      have this : (r + 1) * k + 0 = (r + 1) * k + ((d + 1) * k + n * k * c) := by
        calc (r + 1) * k + 0 = n * k * (c + 1) := by rw [Nat.add_zero, hc]
          _ = _ := by rw [← hd]; lib_nat
      have h0 : 0 = (d + 1) * k + n * k * c := Cheb.add_rc ((r + 1) * k) 0 _ ((Nat.add_comm 0 _).trans (this.trans (Nat.add_comm _ _)))
      rw [hk'] at h0
      exact Nat.noConfusion (h0.trans (by lib_nat : (d + 1) * (k' + 1) + n * (k' + 1) * c = (d * (k' + 1) + k' + n * (k' + 1) * c) + 1))

theorem rs_blocks (n : Nat) (h : Nat → Int) (hb : ∀ t r, r < n + 1 → h ((n + 1) * t + r) = if r = 0 then 1 else 0) :
    ∀ t, rs h ((n + 1) * t) = Int.ofNat t
  | 0 => rfl
  | t + 1 => by
    rw [show (n + 1) * (t + 1) = (n + 1) * t + (n + 1) by lib_nat, rs_add, rs_blocks n h hb t]
    have : rs (fun s => h ((n + 1) * t + s)) (n + 1) = rs (fun r => if r = 0 then 1 else 0) (n + 1) := by
      have hh : ∀ L, L ≤ n + 1 → rs (fun s => h ((n + 1) * t + s)) L = rs (fun r => if r = 0 then 1 else 0) L := by
        intro L; induction L with
        | zero => intro _; rfl
        | succ L ih =>
          intro hL
          show h ((n + 1) * t + L) + rs _ L = (if L = 0 then (1 : Int) else 0) + rs _ L
          rw [hb t L hL, ih (Nat.le_of_succ_le hL)]
      exact hh (n + 1) (Nat.le_refl _)
    rw [this, rs_one]; show 1 + Int.ofNat t = Int.ofNat t + 1; lib_int

include hpr in
/-- **#{a : a^k = 1} = k** for p − 1 = n·k. -/
theorem count_nth (n k : Nat) (hnk : J + 1 = n * k) :
    sumK LibInt.intR (F1 J k) (CMInert.allZ (J + 1) (J + 1 + 1)) = Int.ofNat k := by
  obtain ⟨⟨n', hn'⟩, ⟨k', hk'⟩⟩ := pos_of_mul J n k hnk
  obtain ⟨g, hg⟩ := PrimRoot.primitive_root J hpr
  rw [DLog.sum_split J LibInt.intR hpr g hg, pows_rs]
  have h0 : F1 J k (ring (J + 1)).zero = 0 := by
    unfold F1; apply ite_neg'; rw [hk', HasseCM.pw_zero_succ]; exact fun e => PowerSum.one_ne_zero' J e.symm
  subst hn'
  rw [h0, congrArg (rs (fun s => F1 J k (Frobenius.pw (ring (J + 1)) g s))) hnk,
    rs_blocks n' _ (fun t r hr => block J (n' + 1) k hnk g hg t r hr) k]
  show 0 + Int.ofNat k = Int.ofNat k; lib_int

end NthPow

#print axioms NthPow.rs_add
#print axioms NthPow.rs_one
#print axioms NthPow.pows_rs
#print axioms NthPow.block
#print axioms NthPow.rs_blocks
#print axioms NthPow.count_nth
