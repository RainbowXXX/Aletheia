//! Non-TCB default-fuel convenience wrappers around `crate::nbe::*_with_fuel`.

use std::rc::Rc;

use crate::core::{Environment, Term};
use crate::kernel::KernelError;
use crate::level::{Level, Sort};
use crate::nbe::{
    apply_closure_with_fuel, apply_with_fuel, conv_subtype_with_fuel, conv_typed_with_fuel,
    conv_val_with_fuel, eval_cast_with_fuel, eval_obs_eq_with_fuel, eval_with_fuel,
    is_sprop_type_with_fuel, normalize_with_fuel, quote_with_fuel, Closure, Fuel, Lvl, Val,
};

pub fn eval(genv: &Environment, venv: &[Rc<Val>], term: &Term) -> Result<Rc<Val>, KernelError> {
    eval_with_fuel(genv, venv, term, &mut Fuel::default_budget())
}

pub fn apply(genv: &Environment, f: Rc<Val>, a: Rc<Val>) -> Result<Rc<Val>, KernelError> {
    apply_with_fuel(genv, f, a, &mut Fuel::default_budget())
}

pub fn apply_closure(
    genv: &Environment,
    cl: &Closure,
    arg: Rc<Val>,
) -> Result<Rc<Val>, KernelError> {
    apply_closure_with_fuel(genv, cl, arg, &mut Fuel::default_budget())
}

pub fn eval_obs_eq(
    genv: &Environment,
    ty_sort: &Sort,
    ty: Rc<Val>,
    lhs: Rc<Val>,
    rhs: Rc<Val>,
) -> Result<Rc<Val>, KernelError> {
    eval_obs_eq_with_fuel(genv, ty_sort, ty, lhs, rhs, &mut Fuel::default_budget())
}

pub fn eval_cast(
    genv: &Environment,
    level: &Rc<Level>,
    from: Rc<Val>,
    to: Rc<Val>,
    eq: Rc<Val>,
    val: Rc<Val>,
) -> Result<Rc<Val>, KernelError> {
    eval_cast_with_fuel(genv, level, from, to, eq, val, &mut Fuel::default_budget())
}

pub fn quote(genv: &Environment, lvl: Lvl, val: &Val) -> Result<Rc<Term>, KernelError> {
    quote_with_fuel(genv, lvl, val, &mut Fuel::default_budget())
}

pub fn is_sprop_type(
    genv: &Environment,
    var_types: &[Rc<Val>],
    ty: &Val,
) -> Result<bool, KernelError> {
    is_sprop_type_with_fuel(genv, var_types, ty, &mut Fuel::default_budget())
}

pub fn conv_typed(
    genv: &Environment,
    lvl: Lvl,
    var_types: &[Rc<Val>],
    ty: &Val,
    v1: &Val,
    v2: &Val,
) -> Result<bool, KernelError> {
    conv_typed_with_fuel(genv, lvl, var_types, ty, v1, v2, &mut Fuel::default_budget())
}

pub fn conv_subtype(
    genv: &Environment,
    lvl: Lvl,
    var_types: &[Rc<Val>],
    v1: &Val,
    v2: &Val,
) -> Result<bool, KernelError> {
    conv_subtype_with_fuel(genv, lvl, var_types, v1, v2, &mut Fuel::default_budget())
}

pub fn conv_val(
    genv: &Environment,
    lvl: Lvl,
    var_types: &[Rc<Val>],
    v1: &Val,
    v2: &Val,
    allow_cumul: bool,
) -> Result<bool, KernelError> {
    conv_val_with_fuel(
        genv,
        lvl,
        var_types,
        v1,
        v2,
        allow_cumul,
        &mut Fuel::default_budget(),
    )
}

pub fn normalize(genv: &Environment, term: &Term) -> Result<Rc<Term>, KernelError> {
    normalize_with_fuel(genv, term, &mut Fuel::default_budget())
}
