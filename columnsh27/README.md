# Transferencia a las columnas históricas

Tras importar `ColumnsTransfer27`, el teorema `History27.columnsTransfer` demuestra `OddCoverIntegration27.ColumnsTransfer` sin hipótesis. La equivalencia se obtiene probando ambos lados para el presupuesto concreto `OddCoverSum21.budget`. No se afirma para presupuestos arbitrarios.

- `History27.every` comprueba con `native_decide` el subtotal de las dos tablas históricas verticales para cada entrada independiente, cada par de filas relacionadas por `twins19` y las 28 posiciones de cada fila. La cota procede de la palabra de índice 12.
- `History27.cost_le` transporta por simetría los máximos horizontales restringidos y los acota mediante los máximos libres. `History27.from_entry` los suma al subtotal vertical y aplica el presupuesto de la entrada correspondiente. `History27.columns_of_split` pasa al mínimo del presupuesto.
- `History27.columns`, `History27.separate` y `History27.splitOrigins` usan `Exact27.paid`. El teorema `History27.initial` reduce `Initial23` a `InitialBills`.

## Reproducción

Compilar primero `Rank27` e `Independent27`, con sus dependencias transitivas en `LEAN_PATH`. Desde la raíz del repositorio, ejecutar en un directorio de salida vacío.

```bash
REPLAY=1 bash columnsh27/check_columns27.sh "$historical" "$independent" "$out"
```

Las primeras dos rutas contienen respectivamente `Rank27.olean` e `Independent27.olean`. Si se omite la tercera, se usa un directorio temporal. La modalidad `GENERATE_ONLY=1` comprueba las sumas SHA-256 sin compilar. El registro `checked.log` recoge la compilación y la repetición del módulo final con Lean 4.28.0.

La comparación numérica usa `Lean.ofReduceBool` y `Lean.trustCompiler`, que figuran en el informe de axiomas además de los habituales de Lean. El transporte `cost_le` solo necesita los axiomas habituales.
