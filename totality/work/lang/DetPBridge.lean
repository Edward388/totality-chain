/-
  lang/DetPBridge — the Laplace determinant GalRep.detP over ℤ[x], evaluated in a commutative ring, is the column
  determinant DetN.det (LGL P2d-0, K7c, MG9d-3c-3h: towards Cayley–Hamilton for the multiplication matrices of a
  layer). For a square table P of integer polynomials, a ring map φ : ℤ → K and x ∈ K (lang/DetPEval.evR),
      evR (detP n (tab P n)) = DetN.det n [c_0, …, c_(n−1)],   c_j = (i ↦ evR (P i j))              (bridge)
  where the columns c_j are listed by lstC. Both sides expand along the first row; the walk lemma (walk) matches
  the sign-alternating sum GalRep.lapSum, started at the column j, with the walk DetN.lapS whose list of passed
  columns has length j (signs: lang/DetPEval.evR_sg, from lang/ModTwo). Deleting the column c of the columns and
  dropping the first row is the column list of the minor table (i, c′) ↦ P (i + 1) (skip c c′) of
  lang/DetPTab.detP_tab (drop_lstC, map_lstC), so the minors match by induction on n.
    lstC, len_lstC, nth0, nth0_lstC, dropL, drop_lstC, map_lstC, zero_add', idx, walk, bridge
  Lean 4 core plus lang/DetPEval, lang/DetPTab; proofs by hand (lib_ring), no axioms.
-/
import lang.DetPEval
import lang.DetPTab
import lib.RingTac

namespace DetPBridge

open DetChain LibRing
open LibInt (intR)
open Found.Mot55 (RHom)
open NumField (ZP addZ scZ mulZ)
open GalRep (detP lapSum)
open DetPTab (lst tab skip)
open DetPEval (evR)

section
variable {R : Type}

/-- the list of columns g 0, …, g (t − 1). -/
def lstC (g : Nat → Nat → R) : Nat → List (Nat → R)
  | 0 => []
  | t + 1 => g 0 :: lstC (fun c => g (c + 1)) t

theorem len_lstC : ∀ (t : Nat) (g : Nat → Nat → R), (lstC g t).length = t
  | 0, _ => rfl
  | t + 1, g => congrArg (· + 1) (len_lstC t (fun c => g (c + 1)))

/-- the row-0 entry of the column c. -/
def nth0 (z : R) : List (Nat → R) → Nat → R
  | [], _ => z
  | c :: _, 0 => c 0
  | _ :: l, j + 1 => nth0 z l j

theorem nth0_lstC (z : R) : ∀ (t : Nat) (g : Nat → Nat → R) (c : Nat), c < t → nth0 z (lstC g t) c = g c 0
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | t + 1, g, c + 1, h => nth0_lstC z t (fun c => g (c + 1)) c (Nat.lt_of_succ_lt_succ h)

/-- delete the entry j. -/
def dropL {α : Type} : List α → Nat → List α
  | [], _ => []
  | _ :: l, 0 => l
  | a :: l, j + 1 => a :: dropL l j

theorem drop_lstC : ∀ (t : Nat) (g : Nat → Nat → R) (c : Nat), c < t + 1 →
    dropL (lstC g (t + 1)) c = lstC (fun c' => g (skip c c')) t
  | _, _, 0, _ => rfl
  | 0, _, c + 1, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero c)
  | t + 1, g, c + 1, h => congrArg (List.cons (g 0)) (drop_lstC t (fun c => g (c + 1)) c (Nat.lt_of_succ_lt_succ h))

theorem map_lstC : ∀ (t : Nat) (g : Nat → Nat → R), (lstC g t).map DetN.shc = lstC (fun c => DetN.shc (g c)) t
  | 0, _ => rfl
  | t + 1, g => congrArg (List.cons (DetN.shc (g 0))) (map_lstC t (fun c => g (c + 1)))

end

theorem zero_add' : ∀ c : Nat, 0 + c = c
  | 0 => rfl
  | c + 1 => congrArg (· + 1) (zero_add' c)

theorem idx (j : Nat) : ∀ c : Nat, j + 1 + c = j + (c + 1)
  | 0 => rfl
  | c + 1 => congrArg (· + 1) (idx j c)

section
variable {R : Type} (K : CRing R) (φ : RHom intR K) (x : R)

/-- **the walk**: the expansion GalRep.lapSum started at the column j against DetN.lapS with j passed columns. -/
theorem walk (n : Nat) (minor : Nat → ZP) : ∀ (r j : Nat) (pre xs : List (Nat → R)) (a : Nat → ZP),
    pre.length = j →
    (∀ c, c < r → evR K φ x (a c) = nth0 K.zero xs c) →
    (∀ c, c < r → evR K φ x (minor (j + c)) = DetN.det K n ((pre ++ dropL xs c).map DetN.shc)) →
    xs.length = r →
    evR K φ x (lapSum minor (lst a r) j) = DetN.lapS K (DetN.det K n) pre xs []
  | 0, _, _, [], _, _, _, _, _ => rfl
  | 0, _, _, _ :: _, _, _, _, _, hl => nomatch hl
  | _ + 1, _, _, [], _, _, _, _, hl => nomatch hl
  | r + 1, j, pre, c :: cs, a, hp, h0, hm, hl => by
    have e1 : evR K φ x (a 0) = c 0 := h0 0 (Nat.zero_lt_succ r)
    have e2 : evR K φ x (minor j) = DetN.det K n ((pre ++ cs).map DetN.shc) := hm 0 (Nat.zero_lt_succ r)
    have ih : evR K φ x (lapSum minor (lst (fun k => a (k + 1)) r) (j + 1))
        = DetN.lapS K (DetN.det K n) (pre ++ [c]) cs [] :=
      walk n minor r (j + 1) (pre ++ [c]) cs (fun k => a (k + 1))
        ((DetN.len_app' pre [c]).trans (congrArg (· + 1) hp))
        (fun k hk => h0 (k + 1) (Nat.succ_lt_succ hk))
        (fun k hk => by
          have e := hm (k + 1) (Nat.succ_lt_succ hk)
          rw [idx j k, DetN.app_assoc']
          exact e)
        (congrArg Nat.pred hl)
    show evR K φ x (addZ (scZ (if j % 2 == 0 then 1 else -1) (mulZ (a 0) (minor j)))
        (lapSum minor (lst (fun k => a (k + 1)) r) (j + 1)))
      = K.add (DetN.sgn K pre.length (K.mul (c 0) (DetN.det K n ((pre ++ (cs ++ [])).map DetN.shc))))
          (DetN.lapS K (DetN.det K n) (pre ++ [c]) cs [])
    rw [DetPEval.evR_addZ, DetPEval.evR_sg, DetPEval.evR_mulZ, e1, e2, ih, hp, DetN.app_nil']

/-- **evR (detP n (tab P n)) = DetN.det n (columns of evR ∘ P).** -/
theorem bridge : ∀ (n : Nat) (P : Nat → Nat → ZP),
    evR K φ x (detP n (tab P n)) = DetN.det K n (lstC (fun c i => evR K φ x (P i c)) n)
  | 0, _ => by
    show K.add (φ.f 1) (K.mul x K.zero) = K.one
    rw [show φ.f 1 = K.one from φ.one]
    lib_ring
  | k + 1, P => by
    rw [DetPTab.detP_tab]
    exact walk K φ x k _ (k + 1) 0 [] (lstC (fun c i => evR K φ x (P i c)) (k + 1)) (P 0) rfl
      (fun c hc => (nth0_lstC K.zero (k + 1) (fun c i => evR K φ x (P i c)) c hc).symm)
      (fun c hc => by
        show evR K φ x (detP k (tab (fun i c' => P (i + 1) (skip (0 + c) c')) k))
          = DetN.det K k ((dropL (lstC (fun c i => evR K φ x (P i c)) (k + 1)) c).map DetN.shc)
        rw [zero_add' c, bridge k (fun i c' => P (i + 1) (skip c c')), drop_lstC k _ c hc, map_lstC]
        rfl)
      (len_lstC (k + 1) _)

end

end DetPBridge

#print axioms DetPBridge.lstC
#print axioms DetPBridge.len_lstC
#print axioms DetPBridge.nth0
#print axioms DetPBridge.nth0_lstC
#print axioms DetPBridge.dropL
#print axioms DetPBridge.drop_lstC
#print axioms DetPBridge.map_lstC
#print axioms DetPBridge.zero_add'
#print axioms DetPBridge.idx
#print axioms DetPBridge.walk
#print axioms DetPBridge.bridge
