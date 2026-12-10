import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open scoped BigOperators

inductive KadeBox.HArrow
  | left
  | right
  deriving DecidableEq

inductive KadeBox.VArrow
  | up
  | down
  deriving DecidableEq

instance : Fintype KadeBox.HArrow :=
  ⟨{KadeBox.HArrow.left, KadeBox.HArrow.right}, fun h => by cases h <;> simp⟩

instance : Fintype KadeBox.VArrow :=
  ⟨{KadeBox.VArrow.up, KadeBox.VArrow.down}, fun v => by cases v <;> simp⟩

variable {K : Type*} [Field K]

def KadeBox.a (p t : K) : K := p * t - 1 / (p * t)

def KadeBox.b (t : K) : K := t - 1 / t

def KadeBox.c (p : K) : K := p - 1 / p

def KadeBox.vertexWeight (p t : K) : KadeBox.HArrow → KadeBox.HArrow → KadeBox.VArrow → KadeBox.VArrow → K
  | .right, .right, .up, .up => KadeBox.a p t
  | .left, .left, .down, .down => KadeBox.a p t
  | .left, .left, .up, .up => KadeBox.b t
  | .right, .right, .down, .down => KadeBox.b t
  | .right, .left, .up, .down => KadeBox.c p
  | .left, .right, .down, .up => KadeBox.c p
  | _, _, _, _ => 0

def KadeBox.leftWall (p x ξ : K) : KadeBox.HArrow → KadeBox.HArrow → K
  | .right, .left => KadeBox.b (x * ξ)
  | .left, .right => KadeBox.b (x / (p * ξ))
  | _, _ => 0

def KadeBox.rightWall (p x ξ : K) : KadeBox.HArrow → KadeBox.HArrow → K
  | .left, .right => KadeBox.b (x * ξ)
  | .right, .left => KadeBox.b (x * p / ξ)
  | _, _ => 0

def KadeBox.topWall (p y ξ : K) : KadeBox.VArrow → KadeBox.VArrow → K
  | .down, .up => KadeBox.b (y * ξ)
  | .up, .down => KadeBox.b (y * p / ξ)
  | _, _ => 0

def KadeBox.bottomWall (p y ξ : K) : KadeBox.VArrow → KadeBox.VArrow → K
  | .up, .down => KadeBox.b (y * ξ)
  | .down, .up => KadeBox.b (y / (p * ξ))
  | _, _ => 0

def KadeBox.rowParam {M : ℕ} (xs : Fin M → K) (r : Fin (2 * M)) : K :=
  if r.val % 2 = 0 then xs ⟨r.val / 2, by omega⟩ else 1 / xs ⟨r.val / 2, by omega⟩

def KadeBox.colParam {M : ℕ} (ys : Fin M → K) (s : Fin (2 * M)) : K :=
  if s.val % 2 = 0 then ys ⟨s.val / 2, by omega⟩ else 1 / ys ⟨s.val / 2, by omega⟩

def KadeBox.Z (M : ℕ) (p : K) (xs ys : Fin M → K) (ξL ξU ξR ξD : K) : K :=
  ∑ h : Fin (2 * M) → Fin (2 * M + 1) → KadeBox.HArrow, ∑ v : Fin (2 * M) → Fin (2 * M + 1) → KadeBox.VArrow,
    (∏ i : Fin M,
        KadeBox.leftWall p (xs i) ξL (h ⟨2 * i.val, by omega⟩ 0) (h ⟨2 * i.val + 1, by omega⟩ 0) *
          KadeBox.rightWall p (xs i) ξR (h ⟨2 * i.val, by omega⟩ (Fin.last _))
            (h ⟨2 * i.val + 1, by omega⟩ (Fin.last _))) *
      (∏ j : Fin M,
        KadeBox.topWall p (ys j) ξU (v ⟨2 * j.val, by omega⟩ 0) (v ⟨2 * j.val + 1, by omega⟩ 0) *
          KadeBox.bottomWall p (ys j) ξD (v ⟨2 * j.val, by omega⟩ (Fin.last _))
            (v ⟨2 * j.val + 1, by omega⟩ (Fin.last _))) *
      ∏ r : Fin (2 * M), ∏ s : Fin (2 * M),
        KadeBox.vertexWeight p (KadeBox.rowParam xs r / KadeBox.colParam ys s)
          (h r s.castSucc) (h r s.succ) (v s r.castSucc) (v s r.succ)

def KadeBox.W (p x y : K) : K := KadeBox.a p (x * y) * KadeBox.a p (1 / (x * y)) * KadeBox.a p (x / y) * KadeBox.a p (y / x)

def KadeBox.FLU (p x ξL ξU : K) : K := KadeBox.b (x * ξL) * KadeBox.b (x * p / ξU) + KadeBox.b (x / (p * ξL)) * KadeBox.b (x * ξU)

def KadeBox.FDR (p y ξD ξR : K) : K := KadeBox.b (y * ξD) * KadeBox.b (y * p / ξR) + KadeBox.b (y / (p * ξD)) * KadeBox.b (y * ξR)

def KadeBox.formula (M : ℕ) (p : K) (xs ys : Fin M → K) (ξL ξU ξR ξD : K) : K :=
  (∏ i, ∏ j, (xs i / ys j - ys j / xs i) * KadeBox.W p (xs i) (ys j)) /
      (∏ i, ∏ j ∈ Finset.Ioi i, (xs j / xs i - xs i / xs j) * (ys i / ys j - ys j / ys i)) *
    (Matrix.of fun i j => KadeBox.c p ^ 2 * KadeBox.a p (xs i * ys j) * KadeBox.a p (1 / (xs i * ys j)) *
        KadeBox.FLU p (xs i) ξL ξU * KadeBox.FDR p (ys j) ξD ξR /
        ((xs j / ys i - ys i / xs j) * KadeBox.W p (xs i) (ys j))).det

/-- Equation (2.38) for the arrow-reflecting square box, with q interpreted as p. -/
def wishpool_target_prop : Prop :=
  ∀ (M : ℕ) (p : ℂ) (xs ys : Fin M → ℂ) (ξL ξU ξR ξD : ℂ),
    p ≠ 0 → ξL ≠ 0 → ξU ≠ 0 → ξR ≠ 0 → ξD ≠ 0 → (∀ i, xs i ≠ 0) → (∀ j, ys j ≠ 0) →
    (∀ i j, xs j / ys i - ys i / xs j ≠ 0) → (∀ i j, KadeBox.W p (xs i) (ys j) ≠ 0) →
    (∀ i j, i < j → (xs j / xs i - xs i / xs j) * (ys i / ys j - ys j / ys i) ≠ 0) →
    KadeBox.Z M p xs ys ξL ξU ξR ξD = KadeBox.formula M p xs ys ξL ξU ξR ξD
