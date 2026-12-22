import SvGolf.TaskSeq

namespace SvGolf.Tasks

/- The declaration language used by the published weight checker.  This is a
   semantic syntax tree.  The checker performs the finite range and guard
   checks at declaration time, while the task statements carry those checks as
   propositions on the declaration witness. -/
inductive FormulaName
  | i | j | p | n | e | r
deriving DecidableEq, Repr

inductive CmpOp
  | lt | le | gt | ge | eq | ne
deriving DecidableEq, Repr

mutual
  inductive FormulaExpr
    | const (value : Int)
    | var (name : FormulaName)
    | neg (x : FormulaExpr)
    | add (x y : FormulaExpr)
    | sub (x y : FormulaExpr)
    | mul (x y : FormulaExpr)
    | div (x y : FormulaExpr)
    | mod (x y : FormulaExpr)
    | min (x y : FormulaExpr)
    | max (x y : FormulaExpr)
    | ceilDiv (x y : FormulaExpr)
    | ite (test : FormulaCmp) (yes no : FormulaExpr)
  deriving Repr

  inductive FormulaCmp
    | make (op : CmpOp) (x y : FormulaExpr)
  deriving Repr
end

mutual
  def FormulaExpr.eval (env : FormulaName → Int) : FormulaExpr → Int
    | .const value => value
    | .var name => env name
    | .neg x => -x.eval env
    | .add x y => x.eval env + y.eval env
    | .sub x y => x.eval env - y.eval env
    | .mul x y => x.eval env * y.eval env
    | .div x y => if y.eval env = 0 then 0 else Int.fdiv (x.eval env) (y.eval env)
    | .mod x y => if y.eval env = 0 then 0 else Int.fmod (x.eval env) (y.eval env)
    | .min x y => min (x.eval env) (y.eval env)
    | .max x y => max (x.eval env) (y.eval env)
    | .ceilDiv x y => if y.eval env = 0 then 0 else -Int.fdiv (-x.eval env) (y.eval env)
    | .ite test yes no => if test.eval env then yes.eval env else no.eval env

  def FormulaCmp.eval (env : FormulaName → Int) : FormulaCmp → Bool
    | .make op x y =>
      match op with
      | .lt => x.eval env < y.eval env
      | .le => x.eval env ≤ y.eval env
      | .gt => x.eval env > y.eval env
      | .ge => x.eval env ≥ y.eval env
      | .eq => x.eval env = y.eval env
      | .ne => x.eval env ≠ y.eval env
end

mutual
  def FormulaExpr.depth : FormulaExpr → Nat
    | .const _ | .var _ => 1
    | .neg x => x.depth + 1
    | .add x y | .sub x y | .mul x y | .div x y | .mod x y | .min x y | .max x y |
      .ceilDiv x y => max x.depth y.depth + 1
    | .ite c yes no => max c.depth (max yes.depth no.depth) + 1

  def FormulaCmp.depth : FormulaCmp → Nat
    | .make _ x y => max x.depth y.depth + 1
end

mutual
  def FormulaExpr.size : FormulaExpr → Nat
    | .const _ | .var _ => 1
    | .neg x => x.size + 1
    | .add x y | .sub x y | .mul x y | .div x y | .mod x y | .min x y | .max x y |
      .ceilDiv x y => x.size + y.size + 1
    | .ite c yes no => c.size + yes.size + no.size + 1

  def FormulaCmp.size : FormulaCmp → Nat
    | .make _ x y => x.size + y.size + 1
end

mutual
  def FormulaExpr.uses (allowed : FormulaName → Bool) : FormulaExpr → Prop
    | .const _ => True
    | .var name => allowed name = true
    | .neg x => x.uses allowed
    | .add x y | .sub x y | .mul x y | .div x y | .mod x y | .min x y | .max x y |
      .ceilDiv x y => x.uses allowed ∧ y.uses allowed
    | .ite c yes no => c.uses allowed ∧ yes.uses allowed ∧ no.uses allowed

  def FormulaCmp.uses (allowed : FormulaName → Bool) : FormulaCmp → Prop
    | .make _ x y => x.uses allowed ∧ y.uses allowed
end

inductive ImageExpr
  | const (value : Int)
  | weight (row col : FormulaExpr)
  | neg (x : ImageExpr)
  | add (x y : ImageExpr)
  | sub (x y : ImageExpr)
  | mul (x y : ImageExpr)
deriving Repr

def ImageExpr.eval (env : FormulaName → Int) (weight : Nat → Nat → Int) : ImageExpr → Int
  | .const value => value
  | .weight row col => weight (row.eval env).toNat (col.eval env).toNat
  | .neg x => -x.eval env weight
  | .add x y => x.eval env weight + y.eval env weight
  | .sub x y => x.eval env weight - y.eval env weight
  | .mul x y => x.eval env weight * y.eval env weight

mutual
  def ImageExpr.depth : ImageExpr → Nat
    | .const _ => 1
    | .weight row col => max row.depth col.depth + 1
    | .neg x => x.depth + 1
    | .add x y | .sub x y | .mul x y => max x.depth y.depth + 1

  def ImageExpr.size : ImageExpr → Nat
    | .const _ => 1
    | .weight row col => row.size + col.size + 1
    | .neg x => x.size + 1
    | .add x y | .sub x y | .mul x y => x.size + y.size + 1
end

def ImageExpr.uses (x : ImageExpr) (allowed : FormulaName → Bool) : Prop :=
  match x with
  | .const _ => True
  | .weight row col => row.uses allowed ∧ col.uses allowed
  | .neg x => x.uses allowed
  | .add x y | .sub x y | .mul x y => x.uses allowed ∧ y.uses allowed

inductive WeightDeclaration
  | null
  | where (formula : FormulaExpr)
  | image (formula : ImageExpr)
deriving Repr

def mod16 (x : Int) : Nat := (Int.emod x (2 ^ 16 : Int)).toNat

def canonicalIndex (n e i j : Nat) : Nat :=
  ((i / e) * (n / e) + j / e) * e * e + (i % e) * e + j % e

def whereAllowed (x : FormulaName) : Bool :=
  match x with
  | .i | .j | .n | .e | .r => true
  | .p => false

def imageAllowed (x : FormulaName) : Bool :=
  match x with
  | .p | .n | .e | .r => true
  | .i | .j => false

def WeightDeclaration.syntaxValid : WeightDeclaration → Prop
  | .null => True
  | .where formula => formula.depth ≤ 256 ∧ formula.size ≤ 2000 ∧ formula.uses whereAllowed
  | .image formula => formula.depth ≤ 256 ∧ formula.size ≤ 2000 ∧ formula.uses imageAllowed

mutual
  def FormulaExpr.withinLimit (x : Int) : Prop :=
    -(2 ^ 40 : Int) < x ∧ x < 2 ^ 40

  def FormulaExpr.safeAt (env : FormulaName → Int) : FormulaExpr → Prop
    | .const value => FormulaExpr.withinLimit value
    | .var name => FormulaExpr.withinLimit ((FormulaExpr.var name).eval env)
    | .neg x => x.safeAt env ∧ FormulaExpr.withinLimit ((FormulaExpr.neg x).eval env)
    | .add x y => x.safeAt env ∧ y.safeAt env ∧ FormulaExpr.withinLimit ((FormulaExpr.add x y).eval env)
    | .sub x y => x.safeAt env ∧ y.safeAt env ∧ FormulaExpr.withinLimit ((FormulaExpr.sub x y).eval env)
    | .mul x y => x.safeAt env ∧ y.safeAt env ∧ FormulaExpr.withinLimit ((FormulaExpr.mul x y).eval env)
    | .div x y => x.safeAt env ∧ y.safeAt env ∧ y.eval env ≠ 0 ∧
        FormulaExpr.withinLimit ((FormulaExpr.div x y).eval env)
    | .mod x y => x.safeAt env ∧ y.safeAt env ∧ y.eval env ≠ 0 ∧
        FormulaExpr.withinLimit ((FormulaExpr.mod x y).eval env)
    | .min x y => x.safeAt env ∧ y.safeAt env ∧ FormulaExpr.withinLimit ((FormulaExpr.min x y).eval env)
    | .max x y => x.safeAt env ∧ y.safeAt env ∧ FormulaExpr.withinLimit ((FormulaExpr.max x y).eval env)
    | .ceilDiv x y => x.safeAt env ∧ y.safeAt env ∧ y.eval env ≠ 0 ∧
        FormulaExpr.withinLimit ((FormulaExpr.ceilDiv x y).eval env)
    | .ite c yes no => c.safeAt env ∧ yes.safeAt env ∧ no.safeAt env ∧
        FormulaExpr.withinLimit ((FormulaExpr.ite c yes no).eval env)

  def FormulaCmp.safeAt (env : FormulaName → Int) : FormulaCmp → Prop
    | .make _ x y => x.safeAt env ∧ y.safeAt env
end

def ImageExpr.indexSafeAt (env : FormulaName → Int) : ImageExpr → Prop
  | .const _ => True
  | .weight row col => row.safeAt env ∧ col.safeAt env
  | .neg x => x.indexSafeAt env
  | .add x y | .sub x y | .mul x y => x.indexSafeAt env ∧ y.indexSafeAt env

/- Every image-expression intermediate is subject to the same strict bound as
   the declaration formula.  The weight function is supplied explicitly so
   the predicate can be used at the declaration boundary, independently of a
   particular challenge matrix.  The separate `indicesBoundAt` predicate
   checks that the two `toNat` conversions below name entries of that matrix. -/
def ImageExpr.safeAt (env : FormulaName → Int) (weight : Nat → Nat → Int) : ImageExpr → Prop
  | .const value => FormulaExpr.withinLimit value
  | .weight row col =>
      row.safeAt env ∧ col.safeAt env ∧
        FormulaExpr.withinLimit (weight (row.eval env).toNat (col.eval env).toNat)
  | .neg x =>
      x.safeAt env weight ∧
        FormulaExpr.withinLimit ((.neg x : ImageExpr).eval env weight)
  | .add x y =>
      x.safeAt env weight ∧ y.safeAt env weight ∧
        FormulaExpr.withinLimit ((.add x y : ImageExpr).eval env weight)
  | .sub x y =>
      x.safeAt env weight ∧ y.safeAt env weight ∧
        FormulaExpr.withinLimit ((.sub x y : ImageExpr).eval env weight)
  | .mul x y =>
      x.safeAt env weight ∧ y.safeAt env weight ∧
        FormulaExpr.withinLimit ((.mul x y : ImageExpr).eval env weight)

def ImageExpr.indicesBoundAt (env : FormulaName → Int) (n : Nat) : ImageExpr → Prop
  | .const _ => True
  | .weight row col =>
      0 ≤ row.eval env ∧ row.eval env < n ∧ 0 ≤ col.eval env ∧ col.eval env < n
  | .neg x => x.indicesBoundAt env n
  | .add x y | .sub x y | .mul x y => x.indicesBoundAt env n ∧ y.indicesBoundAt env n

end SvGolf.Tasks
