# Máximos redondeados de las mezclas iniciales

El resultado de [Mezclas17.md](Mezclas17.md) acota 5 402 040 comparaciones con los costes propuestos. Aquí se comprueba también que bajar en una unidad el tope de **cualquiera** de los 38 586 registros produce al menos una comparación falsa.

Para cada registro $x$ escribimos $u_x$ para el entero declarado y $v_x$ para el vértice inicial. El lema [least_ceiling](../Lean/Least17.lean) demuestra que $u_x$ es el menor natural $u$ que satisface

$$
120000\,M_{v_x,t}(C_g)\le u\,M_{v_x,t}(R_s)
\quad\text{para todo vértice residual }t.
$$

De aquí se obtiene el menor tope uniforme de cada rama. Las coordenadas de la tabla identifican registros donde se alcanza ese entero.

| Rama inicial | Tope en unidades de $10^{-9}$ | Forma | Código de 7 | Vértice inicial |
|---|---:|---:|---:|---:|
| Sin descuento | 999 537 074 | 5 | 150 | 47 |
| Con descuento | 999 991 505 | 2 | 207 | 11 |

[PeakRows17.lean](../Lean/PeakRows17.lean) comprueba los topes declarados y la pertenencia de ambos registros a la lista inicial. [Worst17.lean](../Lean/Worst17.lean) utiliza los testigos estrictos para probar la optimalidad de los topes uniformes. El máximo redondeado conjunto de esta etapa es **0,999991505**.

## Cómo se verifica que el entero anterior falla

[Lower17.lean](../Lean/Lower17.lean) repite el cálculo de las mezclas en cada registro con $u_x-1$. Los cuatro módulos de datos comprueban que la prueba booleana falla en todos los registros a ese nivel. [Sharp17.lean](../Lean/Sharp17.lean) demuestra que si las 140 desigualdades fuesen válidas, todos los bits de signo requeridos por el verificador estarían activos. Las demás condiciones de la prueba booleana, incluidas las cotas de los campos, se heredan de la comparación positiva en $u_x$. Por consiguiente, existe al menos un vértice residual $t$ tal que

$$
(u_x-1)M_{v_x,t}(R_s)<120000\,M_{v_x,t}(C_g).
$$

[SharpRows17.lean](../Lean/SharpRows17.lean) enlaza esta implicación con los mismos bloques de registros de la revisión 16. El script `python3 exact/lower17.py --check` compara literalmente los cuatro ficheros de pruebas con los 41 bloques de entrada.

Los dos máximos corresponden a las **tablas propuestas** de la rama inicial. Para transferir sus cotas superiores a los costes de la prueba de cobertura se requiere aún la dominación `CostCaps17 T`. Si los costes reales resultan estrictamente inferiores a las entradas propuestas, sus máximos pueden ser menores.

## Repetición

Con los módulos compilados, `bash checks/sharp17.sh` repite los seis módulos de [comprobación del entero anterior](../logs/sharp17.log). A continuación `bash checks/worst17.sh` repite los cuatro módulos del enlace con las comparaciones originales y el lema para [los 280 códigos](Axis17.md). El [registro de este segundo lote](../logs/worst17.log) incluye `initial_threshold`.
