# Revisión 20 · Reducción de los máximos espaciales

El objetivo es $10\leq\omega(Q)$ para una cobertura de los enteros con módulos impares distintos y mayores que uno. El mínimo común múltiplo $Q$ admite exponentes arbitrarios. [Closure20](../Lean/Closure20.lean) demuestra una implicación con dos premisas pendientes. La [auditoría de tipos](../logs/audit20.log) muestra su enunciado.

## Qué se redujo

| Objeto | Antes | Con la reducción exacta | Prueba |
|---|---:|---:|---|
| Máximos de continuación | 550 368 | 441 855 | [ColCount20](../Lean/ColCount20.lean) |
| Comparaciones de marcas exteriores | 53 186 676 | 16 831 074 | [Compare20](../Lean/Compare20.lean) |
| Tarifa baja con marca fija | 70 560 | 40 698 | [Low20](../Lean/Low20.lean) |
| Costes intermedios | 29 260 | 21 000 | [DirectCount20](../Lean/DirectCount20.lean) |
| Costes ordinarios | 266 000 | 253 988 | [DirectCount20](../Lean/DirectCount20.lean) |
| Posiciones secundarias agrupadas | 199 920 | 199 920 | [Grouped18](../Lean/Grouped18.lean) |

Los dos primeros renglones cuentan objetos distintos. Para cada máximo se comparan varias marcas. Las 40 698 posiciones de tarifa baja cuentan órbitas de vértices en los 504 grupos, con la marca fijada. Su número coincide con el de los representantes de las claves originales. Esas dos listas cumplen funciones distintas.

## Reducción exacta

Una marca comprende una rama, una fila, una columna y un bloque. La revisión 19 aportó la sustitución de filas. Ahora [Matrix20](../Lean/Matrix20.lean) comprueba transferencias de cargas entre columnas para cada uno de los dos lados. Un bit representa un grupo y uno de los 28 pares de columna y bloque del vértice residual. Cada transferencia verifica las cargas de salida y llegada. [Local20](../Lean/Local20.lean) comprueba el permiso de cada movimiento a partir de las masas y penalizaciones del grupo.

Para sustituir una marca se necesita un destino retenido que sirva en todas las capas. También hay que cubrir la proyección en que solo se fija la columna y aquella en que solo se fija el bloque. [Trace20](../Lean/Trace20.lean) extrae los testigos de los tres controles y [Routes20](../Lean/Routes20.lean) demuestra `Good retain20`. Si un grupo carece de permisos validados, la definición conserva todas las opciones. Los dos listados utilizados satisfacen el control completo. Cada grupo se verifica con su propio desplazamiento, sin presuponer que el generador asignó índices inyectivos.

Con eso, el recuento de **19 428 234** que era externo en la revisión 19 pasa a ser un teorema. Además, [ColOrbit20](../Lean/ColOrbit20.lean) permite permutar simultáneamente las columnas de masas idénticas y los bloques que determinan. Los máximos se transportan al representante de la órbita. Las cuentas quedan en

$$
12\cdot252+27\cdot16\,253=441\,855,
\qquad
12\cdot2\,860+27\cdot622\,102=16\,831\,074.
$$

[ColTables20](../Lean/ColTables20.lean) y `exact20` prueban la equivalencia con las cotas originales de costes iniciales. Las cuentas son cardinalidades de los dominios. Para verificar una comparación aún hay que evaluar o acotar su expresión.

## Presupuestos con margen

Hay una segunda vía suficiente. Para la rama $b$ y una capa $(u,v)$ sea $M_{buv}$ el máximo entero de los candidatos de la capa, con los pesos del vértice. Cada uno de los ocho máximos restringidos está dominado por $M_{buv}$. Los coeficientes suman $(u+1)(v+1)^2$. Este mismo factor está en el denominador. [Uncoupled20](../Lean/Uncoupled20.lean) controla el redondeo hacia arriba y obtiene

$$
\max_q\sum_{u=0}^{11}\sum_{v=0}^{8} C_{q,u,v}
\leq \max_{b\in\{0,1\}}\sum_{u=0}^{11}\sum_{v=0}^{8}
\left\lceil\frac{M_{buv}}{D_X(u)D_Y(v)}\right\rceil.
$$

La rama se elige una vez para toda la suma. Las otras tres coordenadas pueden cambiar en cada capa. [Reduced20](../Lean/Reduced20.lean) permite restringir los candidatos incluso en esta versión. La relajación puede aumentar el coste. En las posiciones seleccionadas se conserva el máximo original.

* [SparseSelection20](../Lean/SparseSelection20.lean) limita la selección a 2 808 triples de perfil, grupo y vértice. [Charges20](../Lean/Charges20.lean) cubre las comparaciones con marca común mediante un conjunto de cardinalidad a lo sumo **200 262**.
* En las demás posiciones quedan máximos por capa. Las 200 262 comparaciones solo miden la parte que conserva la marca completa. El trabajo total incluye el cálculo por capas, las sumas y las ramas posteriores.
* [Flexible20](../Lean/Flexible20.lean) verifica en el kernel la mezcla de los techos alternativos $A$ con las reservas $R$ para los 38 586 registros iniciales y sus 140 vértices. En las 5 402 040 mezclas se cumple $120\,000\,\mathrm{blend}(A)\le 999\,999\,980\,\mathrm{blend}(R)$. La revisión conserva el límite de $0{,}999999980$ en la escala original. Falta demostrar la dominación de los costes internos por $A$.

## Qué falta

1. `Costs20 proposed20` contiene $504\cdot140=70\,560$ desigualdades. [Tasks20](../Lean/Tasks20.lean) las separa en tarifa baja, comparaciones con marca común, máximos por capa y suma final. La cota alta de [SharpHigh18](../Lean/SharpHigh18.lean) está disponible para las seis formas. La reducción de la tarifa baja usa las permutaciones que fijan la marca y el mínimo de los presupuestos correspondientes.
2. `Later20` conserva los 107 registros secundarios y exige los costes directos de las filas representantes. [DirectRows20](../Lean/DirectRows20.lean) solo identifica filas que preservan la marca, el sitio inicial, los pesos y la forma. El coste común tiene que caber en el menor presupuesto de la clase. En total hay 474 908 posiciones posteriores, contando las agrupadas.

La ruta flexible llega directamente a la partición de `Primary15`. Una cota más holgada en una entrada no tiene por qué pagar el antiguo techo individual. Por eso se demuestran de nuevo las mezclas y se usa [Join20](../Lean/Join20.lean). La ruta exacta se mantiene en `exact_rank20` con los techos originales.

## Reproducción

Con Lean 4.28.0 se compilaron los 32 módulos nuevos. LeanChecker repitió 592 declaraciones seguras en cinco lotes. La [auditoría](../logs/audit20.log) revisó 38 consultas de axiomas y recorrió las fuentes. El [control de archivos](../logs/quick20.log) reúne la cobertura de los registros históricos y actuales de 427 módulos. La reproducción completa del proyecto desde cero es una comprobación separada.

Desde la raíz, `bash checks/reproduce20.sh` regenera las propuestas y contrasta las cuentas con Python y C++17. El [registro externo](../logs/reproduce20.log) sirve para reproducir los candidatos. La validez de los teoremas no depende de la ejecución de esos programas.

Desde `Lean`, `lake env bash check_all.sh` compila el proyecto. Con los módulos ya compilados, `lake env bash ../checks/batches20.sh` repite los lotes [transferencias](../logs/edges20.log), [mezclas](../logs/blend20.log), [costes posteriores y tarifa baja](../logs/back20.log), [órbitas e implicación](../logs/paths20.log) y [recuentos](../logs/totals20.log). El control final inspecciona las dependencias transitivas y las fuentes. Los registros históricos de las revisiones anteriores se conservan por separado.
