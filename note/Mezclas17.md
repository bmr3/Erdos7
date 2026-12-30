# La mezcla en los 140 vértices residuales de la etapa inicial

Los 38 586 registros iniciales de [SummaryData16.lean](../Lean/SummaryData16.lean) comparten 504 tablas de coste. Dos registros pueden usar la misma tabla si tienen la misma forma, el mismo código de 7 y el mismo indicador de descuento. El vértice inicial y el tope del cociente sí intervienen en la comparación final.

[Classes17.lean](../Lean/Classes17.lean) prueba que la lista de índices de tabla tiene 504 elementos sin repeticiones y contiene el índice de cada registro inicial. Para la forma $s$, el código de 7 $j$ y el indicador $d$ se usa $g=2(280s+j)+d$.

## Qué se comprueba

Sean $C_g$ la tabla propuesta, $R_s$ la reserva, $v$ el vértice inicial, $t$ el residual y $u$ el tope entero de ese registro. Escribamos $M_{v,t}(X)$ para la combinación `fastBlend v t X`. Se verifica

$$
120000 M_{v,t}(C_g) \le u M_{v,t}(R_s)
$$

para los 140 valores de $t$ de cada uno de los 38 586 registros. Son **5 402 040 desigualdades**. [ScanLink17.lean](../Lean/ScanLink17.lean) enlaza los 41 bloques comprobados con las filas originales por igualdad definicional. [Fuel17.lean](../Lean/Fuel17.lean) calcula las 840 reservas. En [JoinBlend17.lean](../Lean/JoinBlend17.lean), `reserves17` identifica esas cantidades con `reserveN` y `blends17` expresa la desigualdad con la reserva matemática.

Para deducir la cláusula `initial` de `Checks16`, el lema `initial_of_costs` utiliza todavía `CostCaps17 T`. Esta proposición pide probar que `baseCostN`, calculado con las tarifas $T$, está acotado por $C_g(t)$ en las $504\times140=70\,560$ posiciones. Ahí intervienen los máximos espaciales anteriores a la mezcla. La comprobación de las mezclas por sí sola deja pendiente ese paso y las otras tres cláusulas de `Checks16`.

## Por qué bastan operaciones sobre enteros

Se empaquetan 140 campos en base $2^{64}$, ordenados por $28r+7c+b$. Para cada campo se calcula

$$
D=2^{54}+uR_s-120000C_g.
$$

Las máscaras verifican $C_g<2^{37}$ y $R_s<2^{21}$. Con $u<10^9$ se obtiene $0\le D<2^{55}$. Al combinar las coordenadas de bloque, columna y fila, los pesos totales sucesivos son 5, 25 y 75. Los campos permanecen separados en la resta y en todas las sumas. Por linealidad,

$$
M_{v,t}(D)+120000M_{v,t}(C_g)
=75\cdot2^{54}+uM_{v,t}(R_s).
$$

La última máscara exige que el bit 63 de cada campo esté activado al sumar $2^{63}-75\cdot2^{54}$ a la mezcla. [BlendSlots17.lean](../Lean/BlendSlots17.lean) y [Conservation17.lean](../Lean/Conservation17.lean) prueban que no hay desbordamiento y que la condición implica la desigualdad buscada.

## Repetición

Después de compilar los módulos con Lean 4.28, `bash checks/packed17.sh` repite la verificación de los doce módulos de cálculo y sus lemas aritméticos. El [registro](../logs/packed17.log) enumera las 259 declaraciones seguras verificadas. Esta repetición se limita a los doce módulos indicados en el script. El enlace con las definiciones de la etapa inicial se compila aparte.

Para contrastar las propuestas con el cálculo externo, se puede ejecutar desde la raíz del proyecto

```bash
bash exact/compile.sh
OPENBLAS_NUM_THREADS=1 python3 exact/blend17.py --check
```

El generador reconstruye los cinco ficheros de datos y comprueba la máscara de grupos. La coincidencia de los ficheros es un control de reproducción independiente de la demostración de `CostCaps17`.
